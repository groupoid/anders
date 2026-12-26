open Language.Prelude
open Language.Spec
open Formula
open Trace
open Elab
open Term
open Sequence
open Rbv

let lift ts = System.map strict_face ts

let timeout = 10.0
let startTime = ref (Unix.gettimeofday ())
let fuel = ref 0
let conv_depth = ref 0
let ivar_depth = ref 0
let reset_conv_depth () = conv_depth := 0
let c_eval = ref 0
let c_trans_glue = ref 0
let c_trans_glue_full = ref 0
let c_contr = ref 0
let c_homcom = ref 0
let c_idtoeqv = ref 0
let c_eval_sup = ref 0
let c_homcom_sup = ref 0
let c_path_body = ref 0
let c_path_body_sup = ref 0
let reset_fuel () =
  startTime := Unix.gettimeofday ();
  fuel := 5000000;
  ivar_depth := 0;
  c_eval := 0; c_trans_glue := 0; c_trans_glue_full := 0; c_contr := 0; c_homcom := 0; c_idtoeqv := 0;
  c_eval_sup := 0; c_homcom_sup := 0; c_path_body := 0; c_path_body_sup := 0;
  Term.c_sup_hit := 0; Term.c_sup_miss := 0; Term.c_sup_lam := 0

(* Restore the interval depth captured when a closure was built.
   A free VI binder increments it; instantiating that binder to 0 or 1 does not. *)
let at_depth d f =
  let saved = !ivar_depth in
  ivar_depth := d;
  Fun.protect ~finally:(fun () -> ivar_depth := saved) f

let rec nat_numeral = function
  | VZero -> true
  | VSucc n -> nat_numeral n
  | _ -> false

(* Depth-0 hcomp / hfill on these values is the value itself. *)
let discrete_constant t v = match t, v with
  | VUnit, VStar -> true
  | VBool, (VFalse | VTrue) -> true
  | VNat, v -> nat_numeral v
  | _ -> false

(* Metatheoretic predecessor. Never calls extSucc, so a stuck face stays a VPred. *)
let pred_face v = match v with
  | VSucc n -> n
  | VHComp (VNat, _, _, VSucc n) when !ivar_depth = 0 -> n
  | _ -> VPred v

(* Point of a disc face. A hub, a spoke, or any other constructor is not
   entered: on the boundary it agrees with the base point. *)
let disc_point base v = match v with
  | VBase (_, _, x) -> x
  | VHComp (VDisc _, _, _, VBase (_, _, x)) when !ivar_depth = 0 -> x
  | _ -> base

(* B-component of a coequ face. resp is not applied. *)
let coequ_point base v = match v with
  | VIota2 (_, _, _, _, x) -> x
  | VHComp (VCoequ _, _, _, VIota2 (_, _, _, _, x)) when !ivar_depth = 0 -> x
  | _ -> base

let conv_cache_size = 131072
let conv_cache = Array.make conv_cache_size (VHole, VHole, false)
let conv_cache_idx = ref 0

let act_cache_size = 262144
let act_cache = Array.make act_cache_size (Env.empty, VHole, VHole)
let act_cache_idx = ref 0

let app_cache_size = 262144
let app_cache = Array.make app_cache_size (VHole, VHole, VHole)

let transport_cache_size = 32768
let transport_cache = Array.make transport_cache_size (VHole, VHole, VHole, VHole)
let is_idfun_cache_size = 32768
let is_idfun_cache = Array.make is_idfun_cache_size (VHole, false)
let idtoeqv_cache_size = 32768
let idtoeqv_cache = Array.make idtoeqv_cache_size (Ident ("", 0L), VHole, VHole)

let clear_caches () =
  clear_term_caches ();
  Array.fill conv_cache 0 conv_cache_size (VHole, VHole, false);
  Array.fill act_cache 0 act_cache_size (Env.empty, VHole, VHole);
  Array.fill app_cache 0 app_cache_size (VHole, VHole, VHole);
  Array.fill transport_cache 0 transport_cache_size (VHole, VHole, VHole, VHole);
  Array.fill is_idfun_cache 0 is_idfun_cache_size (VHole, false);
  Array.fill idtoeqv_cache 0 idtoeqv_cache_size (Ident ("", 0L), VHole, VHole)

let app_hits = ref 0
let app_misses = ref 0
let trans_hits = ref 0
let trans_misses = ref 0
let conv_hits = ref 0
let conv_misses = ref 0
let print_stats () =
  if !Options.trace then
    Printf.printf "App Cache: %d hits, %d misses | Trans Cache: %d hits, %d misses | Conv Cache: %d hits, %d misses\n%!"
      !app_hits !app_misses !trans_hits !trans_misses !conv_hits !conv_misses

let burn () =
  fuel := !fuel - 1;
  if !fuel <= 0 then (
    if Unix.gettimeofday () -. !startTime > timeout then (
      Printf.eprintf "STATS eval=%d eval_sup=%d glue=%d glue_full=%d contr=%d homcom=%d homcom_sup=%d path_body=%d/%d idtoeqv=%d app=%d/%d trans=%d/%d sup=%d/%d lam=%d\n%!"
        !c_eval !c_eval_sup !c_trans_glue !c_trans_glue_full !c_contr !c_homcom !c_homcom_sup !c_path_body_sup !c_path_body !c_idtoeqv !app_hits !app_misses !trans_hits !trans_misses !Term.c_sup_hit !Term.c_sup_miss !Term.c_sup_lam;
      failwith "Termination limit reached"
    );
    fuel := 500000
  )

let is_constant_path i v = match v with
  | VAppFormula (f, Var (j, VI)) when i = j -> not (mem i f)
  | VApp (f, Var (j, VI)) when i = j -> not (mem i f)
  | _ -> not (mem i v)

let mem i v = IdentSet.mem i (get_support v)

let is_constant_clos (p, f) =
  let v = f (Var (p, VI)) in
  not (IdentSet.mem p (get_support v))

let is_constant_motive = function
  | VLam (_, clos) -> is_constant_clos clos
  | _ -> false

let rec getRho ctx x = match ctx_find_opt x ctx with
  | Some (sc, _, Value ty, Value v) ->
    if sc = Local && ty = VD1 then
      let d0 = Option.value ~default:0 (Env.find_opt x ctx.lock_depth) in
      let applied = take_n (List.length ctx.locks - d0) ctx.locks in
      if mode_comp_list applied = MOp then revDFormula v else v
    else v
  | Some (_, _, _, Value v) -> v
  | Some (_, _, _, Lazy (g, e, r)) ->
    begin match !r with
    | Some v -> v
    | None ->
      let v = eval { empty_ctx with globals = g } e in
      mark_closed v;
      r := Some v;
      v
    end
  | Some (_, _, _, Exp e)   -> eval ctx e
  | None                    -> Var (x, VHole)

and eval ctx e0 = incr c_eval; if !Term.in_support > 0 then incr c_eval_sup; burn ();
  traceEval e0; match e0 with
  | EPre u               -> VPre u
  | EKan u               -> VKan u
  | EVar x               -> getRho ctx x
  | EHole                -> VHole
  | EPi  (a, (p, b))     -> let t = eval ctx a in VPi  (t, (fresh p, closByVal ctx p t b))
  | ESig (a, (p, b))     -> let t = eval ctx a in VSig (t, (fresh p, closByVal ctx p t b))
  | ELam (a, (p, b))     -> let t = eval ctx a in VLam (t, (fresh p, closByVal ctx p t b))
  | EApp (f, x)          -> app (eval ctx f, eval ctx x)
  | EPair (r, e1, e2)    ->
    let d = !ivar_depth in
    mk_lazy_snd r (eval ctx e1)
      (lazy (at_depth d (fun () -> eval ctx e2)))
      (lazy (let (_, s, _) = delay_eval ctx e2 in s))
  | EFst e               -> vfst (eval ctx e)
  | ESnd e               -> vsnd (eval ctx e)
  | EField (e, p)        -> evalField p (eval ctx e)
  | EId e                -> VId (eval ctx e)
  | ERef e               -> VRef (eval ctx e)
  | EJ e                 -> VJ (eval ctx e)
  | EPathP e             -> VPathP (eval ctx e)
  | EPLam e              -> VPLam (eval ctx e)
  | EAppFormula (e, x)   -> appFormula (eval ctx e) (eval ctx x)
  | EI                   -> VI
  | EDir d               -> VDir d
  | EAnd (e1, e2)        -> andFormula (eval ctx e1, eval ctx e2)
  | EOr (e1, e2)         -> orFormula (eval ctx e1, eval ctx e2)
  | ENeg e               -> negFormula (eval ctx e)
  | ETransp (p, i)       -> VTransp (eval ctx p, eval ctx i)
  | EHComp (t, r, u, u0) -> hcomp (eval ctx t) (eval ctx r) (eval ctx u) (eval ctx u0)
  | EPartial e           -> let (i, _, _) = freshDim () in VLam (VI, (i, fun r -> let ts = mkSystem (List.map (fun mu -> (mu, delay_eval (faceEnv mu ctx) e)) (solve r One)) in VPartialP (VSystem ts, r)))
  | EPartialP (t, r)     -> VPartialP (eval ctx t, eval ctx r)
  | ESystem xs           -> VSystem (evalSystem ctx xs)
  | ESub (a, i, u)       -> VSub (eval ctx a, eval ctx i, eval ctx u)
  | EInc (t, r)          -> VInc (eval ctx t, eval ctx r)
  | EOuc e               -> ouc (eval ctx e)
  | EGlue e              -> VGlue (eval ctx e)
  | EGlueElem (r, u, a)  -> glue (eval ctx r) (eval ctx u) (eval ctx a)
  | EUnglue (r, u, e)    -> unglue (eval ctx r) (eval ctx u) (eval ctx e)
  | EEmpty               -> VEmpty
  | EIndEmpty e          -> VIndEmpty (eval ctx e)
  | EUnit                -> VUnit
  | EStar                -> VStar
  | EIndUnit e           -> VIndUnit (eval ctx e)
  | EBool                -> VBool
  | EFalse               -> VFalse
  | ETrue                -> VTrue
  | EIndBool e           -> VIndBool (eval ctx e)
  | ENat                 -> VNat
  | EZero                -> VZero
  | ESucc e              -> VSucc (eval ctx e)
  | EIndNat (c, z, s)    -> VIndNat (eval ctx c, eval ctx z, eval ctx s)
  | EW (a, (p, b))       -> let t = eval ctx a in W (t, (fresh p, closByVal ctx p t b))
  | ESup (a, b)          -> VSup (eval ctx a, eval ctx b)
  | EIndW (a, b, c)      -> VIndW (eval ctx a, eval ctx b, eval ctx c)
  | EIm e                -> VIm (eval ctx e)
  | EInf e               -> inf (eval ctx e)
  | EJoin e              -> join (eval ctx e)
  | EIndIm (a, b)        -> VIndIm (eval ctx a, eval ctx b)
  | EFla e               -> VFla (eval ctx e)
  | EFlaUnit e           -> flaunit (eval ctx e)
  | EFlaCounit e         -> flacounit (eval ctx e)
  | EIndFla (a, b)       -> VIndFla (eval ctx a, eval ctx b)
  | EModalPi (mu, a, (p, b))  -> let t = eval ctx a in VModalPi (mu, t, (fresh p, closByValMode ctx mu p t b))
  | EModalLam (mu, a, (p, b)) -> let t = eval ctx a in VModalLam (mu, t, (fresh p, closByValMode ctx mu p t b))
  | EModalApp (mu, f, x)      -> app (eval ctx f, eval (lock_ctx mu ctx) x)
  | EOp e                -> op_type (eval ctx e)
  | EOpIntro e           -> op_intro (eval (lock_ctx MOp ctx) e)
  | EOpElim e            -> op_elim (eval (lock_ctx MOp ctx) e)
  | ED1                  -> VD1
  | EDDir d              -> if is_op_flipped ctx then revDFormula (VDDir d) else VDDir d
  | EDAnd (e1, e2)       ->
    let v1 = eval ctx e1 in let v2 = eval ctx e2 in
    if is_op_flipped ctx then orDFormula (v1, v2) else andDFormula (v1, v2)
  | EDOr (e1, e2)        ->
    let v1 = eval ctx e1 in let v2 = eval ctx e2 in
    if is_op_flipped ctx then andDFormula (v1, v2) else orDFormula (v1, v2)
  | EExt e               -> VExt (eval ctx e)
  | EDLam e              -> VDLam (eval ctx e)
  | EDApp (f, x)         -> dapp (eval ctx f) (eval ctx x)
  | ECoequ (a, b, f, g)                -> VCoequ (eval ctx a, eval ctx b, eval ctx f, eval ctx g)
  | EIota2 (a, b, f, g, c)             -> VIota2 (eval ctx a, eval ctx b, eval ctx f, eval ctx g, eval ctx c)
  | EResp (a, b, f, g, c)              -> VResp (eval ctx a, eval ctx b, eval ctx f, eval ctx g, eval ctx c)
  | EIndCoequ (a, b, f, g, x, i, rho)  -> VIndCoequ (eval ctx a, eval ctx b, eval ctx f, eval ctx g, eval ctx x, eval ctx i, eval ctx rho)
  | EDisc (s, a)                       -> VDisc (eval ctx s, eval ctx a)
  | EBase (s, a, x)                    -> VBase (eval ctx s, eval ctx a, eval ctx x)
  | EHub (s, a, f)                     -> VHub (eval ctx s, eval ctx a, eval ctx f)
  | ESpoke (s, a, f, x)                -> VSpoke (eval ctx s, eval ctx a, eval ctx f, eval ctx x)
  | EIndDisc (s, a, x, nc, nh, ns')    -> VIndDisc (eval ctx s, eval ctx a, eval ctx x, eval ctx nc, eval ctx nh, eval ctx ns')

and dapp v x = match v with
  | VDLam f -> app (f, x)
  | VApp (VTransp (VPLam (VLam (VI, (_, g))), phi), u0) ->
    let i' = freshName "ι" in
    begin match g (Var (i', VI)) with
    | VApp (VApp (VExt p, v0), w0) ->
      if orEq phi vone then dapp u0 x else
      if dOrEq x vzero_d then act0 i' vone v0 else
      if dOrEq x vone_d then act0 i' vone w0 else
      if conv (act0 i' vone v0) (transport i' (dapp p vzero_d) phi (act0 i' vzero v0)) &&
         conv (act0 i' vone w0) (transport i' (dapp p vone_d) phi (act0 i' vzero w0))
      then transport i' (dapp p x) phi (dapp u0 x)
      else VDApp (v, x)
    | _ -> VDApp (v, x)
    end
  | VHComp (VApp (VApp (VExt p, v0), w0), r, u, u0) ->
    if dOrEq x vzero_d then v0 else
    if dOrEq x vone_d then w0 else
    let i = freshName "ι" in
    homcom (dapp p x) r i (VSystem (walk (fun f -> dapp f x) r (app (u, dim i)))) (dapp u0 x)
  | _ ->
    begin try
      let (_, u0, u1) = extExt (inferV v) in
      if dOrEq x vzero_d then u0 else if dOrEq x vone_d then u1 else VDApp (v, x)
    with Failure _ as e -> raise e | _ -> VDApp (v, x)
    end

and appFormula v x = match v with
  | VPLam f -> app (f, x)
  | VResp (a, b, f, g, c) ->
    if orEq x vzero then VIota2 (a, b, f, g, app (f, c)) else
    if orEq x vone then VIota2 (a, b, f, g, app (g, c)) else
    VAppFormula (v, x)
  | VSpoke (s, a, f, y) ->
    if orEq x vzero then VHub (s, a, f) else
    if orEq x vone then app (f, y) else
    VAppFormula (v, x)
  | VApp (VTransp (VPLam (VLam (VI, (_, g))), phi), u0) ->
    let i' = freshName "ι" in
    begin match g (Var (i', VI)) with
    | VApp (VApp (VPathP p, v0), w0) ->
      if orEq phi vone then appFormula u0 x else
      if orEq x vzero then act0 i' vone v0 else
      if orEq x vone then act0 i' vone w0 else
      let k = freshName "κ" in
      let uj = appFormula u0 x in
      let r = orFormula (phi, orFormula (x, negFormula x)) in
      comp (fun k -> appFormula (act0 i' k p) x) r k
        (VSystem (unionSystem (border (solve phi One) uj)
                 (unionSystem (border (solve x Zero) (swap i' k v0))
                               (border (solve x One)  (swap i' k w0))))) uj
    | _ ->
      begin try
        let (_, u0, u1) = extPathP (inferV v) in
        if orEq x vzero then u0 else if orEq x vone then u1 else VAppFormula (v, x)
      with Failure _ as e -> raise e | _ -> VAppFormula (v, x)
      end
    end
  | VHComp (VApp (VApp (VPathP t, v0), w0), r, u, u0) ->
    if orEq r vone then appFormula (app (app (u, vone), VRef vone)) x else
    if orEq x vzero then v0 else
    if orEq x vone then w0 else
    let i = freshName "ι" in
    let walked = walk (fun v' -> v') r (app (u, dim i)) in
    homcom (appFormula t x) (orFormula (r, orFormula (x, negFormula x))) i
      (VSystem (unionSystem (map_face (flip appFormula x) walked)
               (unionSystem (border (solve x One)  w0)
                            (border (solve x Zero) v0))))
      (appFormula u0 x)
  | _       ->
    begin try
      let (_, u0, u1) = extPathP (inferV v) in
      if orEq x vzero then u0 else if orEq x vone then u1 else VAppFormula (v, x)
    with Failure _ as e -> raise e | _ -> VAppFormula (v, x)
    end

and border xs v =
  let supp = get_support v in
  mkSystem (List.map (fun mu -> (mu, mk_face (drop_face mu supp) (lazy (upd mu v)))) xs)

and delay_eval ctx e =
  let names = exp_support IdentSet.empty e in
  let supp =
    IdentSet.fold (fun x acc ->
      match ctx_find_opt x ctx with
      | Some (_, _, _, Value v) -> IdentSet.union (IdentSet.add x acc) (get_support v)
      | Some (_, _, _, Lazy (_, body, r)) ->
        let extra = match !r with
          | Some v -> get_support v
          | None -> exp_support IdentSet.empty body
        in
        IdentSet.union (IdentSet.add x acc) extra
      | _ -> IdentSet.add x acc)
      names IdentSet.empty
  in
  mk_face supp (lazy (eval ctx e))

and partialv t r = VPartialP (VSystem (border (solve r One) t) , r)

and upd mu = act (Env.map dir mu)

and transp p phi u0 = match phi with
  | r when orEq r vone -> u0
  | _ ->
  match p with
  | VPLam (VLam (VI, (i, g))) -> transport i (g (Var (i, VI))) phi u0
  | VRef _ -> u0
  | _ -> VApp (VTransp (p, phi), u0)

and glue r u a = match r, a with
  | r, _ when orEq r vone -> vsnd (vsnd (app (u, VRef vone)))
  | _, VUnglue (_, _, b) -> b
  | _, _ -> VGlueElem (r, u, a)

and unglue r u b = match r, u, b with
  | r, _, _ when orEq r vone -> app (vfst (vsnd (app (u, VRef vone))), b)
  | _, _, VGlueElem (_, _, a) -> ouc a
  | _, _, _ -> VUnglue (r, u, b)

and transport i p phi u0 =
    if orEq phi vone then u0 else
    begin match p with
    | VApp (VApp (VGlue a, _), VSystem s) when orEq phi vzero ->
      let e0 = ref None in
      let e1 = ref None in
      let has_other = ref false in
      System.iter (fun mu e ->
        if Env.cardinal mu = 1 then
          match Env.find_opt i mu with
          | Some Zero -> e0 := Some (force_face e)
          | Some One  -> e1 := Some (force_face e)
          | None -> has_other := true
        else ()
      ) s;
      let use_fast = match !e0, !e1 with
        | Some _, Some f1 when !has_other && is_idEquiv a (vsnd f1) -> false
        | None, Some f1 when !has_other && is_idEquiv a (vsnd f1) -> false
        | _ -> true
      in
      begin match (if use_fast then (!e0, !e1) else (None, None)) with
      | Some f0, Some f1 ->
        let mid = transport i a vzero (app (vfst (vsnd f0), u0)) in
        if is_idEquiv a (vsnd f1) then mid
        else vfst (vfst (app (vsnd (vsnd f1), mid)))
      | Some f0, None ->
        transport i a vzero (app (vfst (vsnd f0), u0))
      | None, Some f1 ->
        let mid = transport i a vzero u0 in
        if is_idEquiv a (vsnd f1) then mid
        else vfst (vfst (app (vsnd (vsnd f1), mid)))
      | None, None ->
        if not (mem i p) then u0 else
        let i_can = Ident ("$i", 0L) in
        let p_can = act (Env.add i (Var (i_can, VI)) Env.empty) p in
        let h = (((val_hash p_can) * 65599) lxor ((val_hash phi) * 31) lxor (val_hash u0)) land (transport_cache_size - 1) in
        let (p', phi', u0', r) = transport_cache.(h) in
        if p_can == p' && phi == phi' && u0 == u0' then (incr trans_hits; r) else
        begin
          incr trans_misses;
          burn ();
          let res = transport_internal i p phi u0 in
          transport_cache.(h) <- (p_can, phi, u0, res);
          res
        end
      end
    | _ ->
    if not (mem i p) then u0 else
    let i_can = Ident ("$i", 0L) in
    let p_can = act (Env.add i (Var (i_can, VI)) Env.empty) p in
    let h = (((val_hash p_can) * 65599) lxor ((val_hash phi) * 31) lxor (val_hash u0)) land (transport_cache_size - 1) in
    let (p', phi', u0', r) = transport_cache.(h) in
    if p_can == p' && phi == phi' && u0 == u0' then (incr trans_hits; r) else
    begin
      incr trans_misses;
      burn ();
      let res = transport_internal i p phi u0 in
      transport_cache.(h) <- (p_can, phi, u0, res);
      res
    end
    end

and transport_internal i p phi u0 = match p, phi, u0 with

  (* transpⁱ G ψ u₀ = glue [φ(i/1) ↦ t′₁] a′₁ : G(i/1), G = Glue [φ ↦ (T,w)] A *)

  | VApp (VApp (VGlue a, _), sys), phi, u0 ->
    incr c_trans_glue;

    let d0 = match phi with VDir d -> d | _ -> Zero in
    let e0 = ref None in
    let e1 = ref None in
    let d1 = if d0 = Zero then One else Zero in

    let has_other = ref false in
    begin match sys with
    | VSystem s ->
      System.iter (fun mu e ->
        match Env.find_opt i mu with
        | Some d ->
          if d = d0 then e0 := Some (force_face e)
          else if d = d1 then e1 := Some (force_face e)
        | None -> has_other := true
      ) s
    | _ -> ()
    end;

    let use_fast = match !e0, !e1 with
      | Some _, Some f1 when orEq phi vzero && !has_other && is_idEquiv a (vsnd f1) -> false
      | None, Some f1 when orEq phi vzero && !has_other && is_idEquiv a (vsnd f1) -> false
      | _ -> true
    in
    let res = match (if use_fast then (!e0, !e1) else (None, None)) with
      | Some f0, Some f1 ->
        let f0 = vfst (vsnd f0) in
        let mid = transport i a phi (app (f0, u0)) in
        if is_idEquiv a (vsnd f1) then Some mid
        else Some (vfst (vfst (app (vsnd (vsnd f1), mid))))
      | Some f0, None ->
        let f0 = vfst (vsnd f0) in
        Some (transport i a phi (app (f0, u0)))
      | None, Some f1 ->
        let mid = transport i a phi u0 in
        if is_idEquiv a (vsnd f1) then Some mid
        else Some (vfst (vfst (app (vsnd (vsnd f1), mid))))
      | None, None -> None
    in

    begin match res with
    | Some v -> v
    | None ->
    incr c_trans_glue_full;
    let s = match sys with VSystem s -> s | _ -> System.empty in
    let s' = forall i s in let psi' = getFormulaV s' in
    let d_cur = !ivar_depth in
    let base_supp = IdentSet.union (get_support phi) (get_support u0) in
    let ts_lazy = System.mapi (fun _ (_, supp, lz) ->
      mk_face (IdentSet.union (IdentSet.add i supp) base_supp)
        (lazy (at_depth d_cur (fun () ->
          let v = Lazy.force lz in
          app (vfst (vsnd v), transFill i (vfst v) phi u0 (dim i)))))) s' in
    let sj k = bimap (fun j -> if i = j then k else dim j) (fun nu (_, supp, lz) ->
      mk_face (drop_face nu supp) (lazy (at_depth d_cur (fun () -> upd nu (Lazy.force lz))))) s in
    let szero = sj vzero in
    let a0 = unglue (getFormulaV szero) (VSystem szero) u0 in
    let phi1 = solve phi One in let ksi = orFormula (phi, psi') in
    let a1 = comp (fun j -> act0 i j a) ksi i (VSystem (unionSystem (border phi1 a0) ts_lazy)) a0 in
    let b = act0 i vone a in
    let s1 = sj vone in
    if System.mem Env.empty s1 then
      let (t, w) = eta (force_face (System.find Env.empty s1)) in
      if is_idEquiv b w then a1
      else if orEq ksi vzero then vfst (vfst (app (vsnd w, a1)))
      else
        let t1 = System.map (fun (_, _, lz) ->
          let v = Lazy.force lz in transFill i (vfst v) phi u0 vone) s' in
        let fib = System.map (fun x -> VPair (ref None, x, idp a1))
          (unionSystem (System.map force_face (border phi1 u0)) t1) in
        vfst (contr (fiber b t (vfst w) a1) (app (vsnd w, a1)) ksi fib)
    else
    let fib_lazy = lazy (at_depth d_cur (fun () ->
      let t1 = System.map (fun (_, _, lz) ->
        let v = Lazy.force lz in transFill i (vfst v) phi u0 vone) s' in
      System.map (fun x -> VPair (ref None, x, idp a1))
        (unionSystem (System.map force_face (border phi1 u0)) t1))) in
    let chi = getFormulaV s1 in
    let extra_supp = IdentSet.union (get_support b) (IdentSet.union (get_support a1) (IdentSet.union (get_support ksi) base_supp)) in
    let fib_entries = System.mapi (fun _ (_, supp, lz) ->
      let full_supp = IdentSet.union supp extra_supp in
      let entry = lazy (at_depth d_cur (fun () ->
        let (t, w) = eta (Lazy.force lz) in
        let w_iseq = if is_idEquiv b w then vsnd (idEquiv b) else vsnd w in
        (t, w, contr (fiber b t (vfst w) a1) (app (w_iseq, a1)) ksi (Lazy.force fib_lazy)))) in
      (full_supp, entry)) s1 in
    let a1'_faces = System.mapi (fun _ (supp, entry) ->
      mk_face (IdentSet.add i supp) (lazy (at_depth d_cur (fun () ->
        let (_, _, p) = Lazy.force entry in appFormula (vsnd p) (dim i))))) fib_entries in
    let a1' = homcom b (orFormula (chi, phi)) i
      (VSystem (unionSystem a1'_faces (border phi1 a1))) a1 in
    let glue_faces = System.mapi (fun _ (supp, entry) ->
      mk_face supp (lazy (at_depth d_cur (fun () ->
        let (t, w, u) = Lazy.force entry in pairv t (pairv w (vfst u)))))) fib_entries in
    glue chi (VSystem glue_faces) a1'
    end

  (* transpⁱ (Coequ A B f g) φ (ι₂ b) = ι₂ (transpⁱ B φ b) *)

  | VCoequ (a, b, f, g), phi, (VIota2 (_, _, _, _, v) as u0) ->
    let a1 = act0 i vone a in let b1 = act0 i vone b in
    let f1 = act0 i vone f in let g1 = act0 i vone g in
    let v1 = transport i b phi v in
    if a == a1 && b == b1 && f == f1 && g == g1 && v == v1 then u0 else
    VIota2 (a1, b1, f1, g1, v1)

  (* transpⁱ (Coequ A B f g) φ (resp a j) = resp (transpⁱ A φ a) j *)

  | VCoequ (a, b, f, g), phi, (VAppFormula (VResp (_, _, _, _, v), (Var (j_id, VI) as j)) as u0) ->
    let a1 = act0 i vone a in let b1 = act0 i vone b in
    let f1 = act0 i vone f in let g1 = act0 i vone g in
    if a == a1 && b == b1 && f == f1 && g == g1 then
      let v1 = transport i a phi v in
      if v == v1 then u0 else VAppFormula (VResp (a1, b1, f1, g1, v1), j)
    else
      let v1 = transport i a phi v in
      let pc = VAppFormula (VResp (a1, b1, f1, g1, v1), j) in
      let b0 = VIota2 (a1, b1, f1, g1, squeeze i b phi (app (f, v))) in
      let b1_ = VIota2 (a1, b1, f1, g1, squeeze i b phi (app (g, v))) in
      let uphi = mkSystem (List.map (fun mu -> (mu, strict_face u0)) (solve phi One)) in
      let sys = unionSystem uphi (mkSystem [(Env.singleton j_id Zero, strict_face b0); (Env.singleton j_id One, strict_face b1_)]) in
      hcomp (VCoequ (a1, b1, f1, g1)) (orFormula (phi, orFormula (dim j_id, negFormula (dim j_id))))
        (VLam (VI, (freshName "k", fun _ -> VSystem sys))) pc

  (* transpⁱ (Disc S A) φ (base a) = base (transpⁱ A φ a) *)

  | VDisc (s, a), phi, (VBase (_, _, v) as u0) ->
    let a1 = act0 i vone a in let s1 = act0 i vone s in
    let v1 = transport i a phi v in
    if a == a1 && s == s1 && v == v1 then u0 else
    VBase (s1, a1, v1)

  (* transpⁱ (Disc S A) φ (hub f) = hub (transpⁱ (S → Disc S A) φ f) *)

  | VDisc (s, a), phi, (VHub (_, _, f) as u0) ->
    let a1 = act0 i vone a in let s1 = act0 i vone s in
    let f1 = transport i (implv s (VDisc (s, a))) phi f in
    if a == a1 && s == s1 && f == f1 then u0 else
    VHub (s1, a1, f1)

  (* transpⁱ (Disc S A) φ (spoke f y j) = spoke (transpⁱ (S → Disc S A) φ f) (transpⁱ S φ y) j *)

  | VDisc (s, a), phi, (VAppFormula (VSpoke (_, _, f, x), j) as u0) ->
    let a1 = act0 i vone a in let s1 = act0 i vone s in
    let f1 = transport i (implv s (VDisc (s, a))) phi f in
    let x1 = transport i s phi x in
    if a == a1 && s == s1 && f == f1 && x == x1 then u0 else
    VAppFormula (VSpoke (s1, a1, f1, x1), j)

  (* transpⁱ (hcomp t r sys u₀) φ a = ... *)

  | VHComp (VKan _, _, sys, u0), phi, a ->
     let u = match sys with VSystem s -> System.map force_face s | _ -> System.empty in
     let u' = System.map eta (forall i u) in
     let psi' = getFormulaV u' in
     let phi1 = solve phi One in
     let t1_and_ts = System.map (fun u ->
       let tf j = transFill i (fst u) phi u0 j in
       (tf vone, app (vfst (snd u), tf (dim i)))) u' in
     let t1 = System.map fst t1_and_ts in
     let ts = System.map snd t1_and_ts in
     let uj k = bimap (fun j -> if i = j then k else dim j) upd u in
     let uzero = uj vzero in
     let a0 = unglue (getFormulaV uzero) (VSystem (lift uzero)) a in
     let ksi = orFormula (phi, psi') in
     let a1 = comp (fun j -> act0 i j u0) ksi i (VSystem (unionSystem (border phi1 a0) (lift ts))) a0 in
     let fib = System.map (fun x -> VPair (ref None, x, idp a1)) (unionSystem (System.map force_face (border phi1 a)) t1) in
     let b = act0 i vone u0 in
     let u1 = System.map eta (uj vone) in
     let fib' = System.map (fun (t, w) ->
       (t, w, contr (fiber b t (vfst w) a1) (app (vsnd w, a1)) ksi fib)) u1 in
     let chi = getFormulaV u1 in
     let a1' = homcom b (orFormula (chi, phi)) i
       (VSystem (unionSystem (lift (System.map (fun (_, _, p) ->
         appFormula (vsnd p) (dim i)) fib')) (border phi1 a1))) a1 in
     glue chi (VSystem (lift (System.map (fun p -> let (t, w, u) = p in
       pairv t (pairv w (vfst u))) fib'))) a1'

  (* transpⁱ U φ A = A *)

  | VKan _, _, _ -> u0

  (* transpⁱ 𝟎 φ u₀ = u₀ *)

  | VEmpty, _, _ -> u0

  (* transpⁱ 𝟏 φ u₀ = u₀ *)

  | VUnit, _, _ -> u0

  (* transpⁱ 𝟐 φ u₀ = u₀ *)

  | VBool, _, _ -> u0

  (* transpⁱ N φ u₀ = u₀ *)

  | VNat, _, _ -> u0

  (* transpⁱ (ℑ A) φ (ℑ-unit a) = ℑ-unit (transpⁱ A φ a) *)

  | VIm t, _, VInf a -> inf (transport i t phi a)

  (* transpⁱ (♭ A) φ (♭-unit a) = ♭-unit (transpⁱ A φ a) *)

  | VFla t, _, VFlaUnit a -> VFlaUnit (transport i t phi a)

  (* transpⁱ (op-mod A) φ (op-in a) = op-in (transpⁱ A φ a) *)

  | VOp t, _, VOpIntro a -> op_intro (transport i t phi a)

  (* transpⁱ (Π (x :_μ A), B) φ u₀ *)

  | VModalPi (mu, t, (x, b)), phi, u0 ->
    if not (mem i t) then
      VModalLam (mu, t, (x, fun x -> transport i (b x) phi (app (u0, x))))
    else
      let x_id = fresh x in
      let j = freshName "ι" in let k = freshName "κ" in
      VModalLam (mu, act0 i vone t, (x_id, fun x ->
        let v = transFill j (act0 i (VNeg (dim j)) t) phi x in
        transport k (swap i k (b (v (VNeg (dim k)))))
          phi (app (u0, v vone))))

  (* transpⁱ (Π (x : A), B) φ u₀ v = transpⁱ B(x/w) φ (u₀ w(i/0)), w = transp-Fill⁻ⁱ A φ v, v : A(i/1) *)

  | VPi (t, (x, b)), phi, u0 ->
    if orEq phi vzero && not (mem i t) && is_idfun t u0 &&
       let y = freshName "x" in not (mem y (b (Var (y, t))))
    then
       vfst (idtoeqv i (b (Var (freshName "x", t))))
    else
    if not (mem i t) then
      VLam (t, (x, fun x -> transport i (b x) phi (app (u0, x))))
    else
      let x_id = fresh x in
      let j = freshName "ι" in let k = freshName "κ" in
      VLam (act0 i vone t, (x_id, fun x ->
        let v = transFill j (act0 i (VNeg (dim j)) t) phi x in
        transport k (swap i k (b (v (VNeg (dim k)))))
          phi (app (u0, v vone))))


  | VSig (VPi (a, (_, b_pi)) as t, (_, b)), phi, u0 ->
    if orEq phi vzero && not (mem i a) && is_idEquiv a u0 &&
       let x = freshName "x" in
       let bx = b_pi (Var (x, a)) in
       not (mem x bx) && conv (b (idfun a)) (isEquiv a bx (idfun a))
    then
       idtoeqv i (b_pi (Var (freshName "x", a))) (* needed for univ-computation in equiv.anders *)
    else
    if not (mem i t) then
      let v1 = vfst u0 in
      let d = !ivar_depth in
      mk_lazy_snd (ref None) v1
        (lazy (at_depth d (fun () -> transport i (b v1) phi (vsnd u0))))
        (lazy (IdentSet.union (IdentSet.remove i (get_support p)) (IdentSet.union (get_support phi) (get_support u0))))
    else
      let j = freshName "ι" in let k = freshName "κ" in
      let v1 = transFill j (swap i j t) phi (vfst u0) in
      let d = !ivar_depth in
      mk_lazy_snd (ref None) (v1 vone)
        (lazy (at_depth d (fun () -> transport k (swap i k (b (v1 (dim k)))) phi (vsnd u0))))
        (lazy (IdentSet.union (IdentSet.remove i (get_support p)) (IdentSet.union (get_support phi) (get_support u0))))

  (* transpⁱ (Σ (x : A), B) φ u₀ = (transpⁱ A φ (u₀.1), transpⁱ B(x/v) φ(u₀.2)), v = transp-Fillⁱ A φ u₀.1 *)

  | VSig (t, (_, b)), phi, u0 ->
    if not (mem i t) then
      let v1 = vfst u0 in
      let d = !ivar_depth in
      mk_lazy_snd (ref None) v1
        (lazy (at_depth d (fun () -> transport i (b v1) phi (vsnd u0))))
        (lazy (IdentSet.union (IdentSet.remove i (get_support p)) (IdentSet.union (get_support phi) (get_support u0))))
    else
      let j = freshName "ι" in let k = freshName "κ" in
      let v1 = transFill j (swap i j t) phi (vfst u0) in
      let d = !ivar_depth in
      mk_lazy_snd (ref None) (v1 vone)
        (lazy (at_depth d (fun () -> transport k (swap i k (b (v1 (dim k)))) phi (vsnd u0))))
        (lazy (IdentSet.union (IdentSet.remove i (get_support p)) (IdentSet.union (get_support phi) (get_support u0))))

  (* transpⁱ (Pathʲ A v w) φ u₀ stays deferred until applied in appFormula *)

  | VApp (VApp (VPathP _, _), _), _, _ ->
    VApp (VTransp (VPLam (VLam (VI, (i, fun j -> act0 i j p))), phi), u0)

  (* transpⁱ (W (x : A), B) φ (sup a f) = sup (transpⁱ A φ a) (transpⁱ (B(v) → W) φ f), v = transp-Fillⁱ A φ a *)

  | W (t, (x, b)), _, VApp (VApp (VSup _, a), f) ->
    let j = freshName "ι" in let k = freshName "κ" in let v1 = transFill j (swap i j t) phi a in
    let v2 = transport k (swap i k (implv (b (v1 (dim k))) (W (t, (x, b))))) phi f in let t' = act0 i vone t in
    VApp (VApp (VSup (t', VLam (t', (fresh x, b >> act0 i vone))), v1 vone), v2)
  | VApp (VApp (VId _, _), _), _, _ ->
    comp (fun j -> act0 i j p) phi i (VSystem System.empty) u0

  | t, _, _ -> VApp (VTransp (VPLam (VLam (VI, (i, fun j -> act0 i j t))), phi), u0)

and transFill i p phi u0 j =
  if j = vzero then u0 else
  if j = vone then transport i p phi u0 else
  let (k, _, _) = freshDim () in
  transport k (act0 i (andFormula (dim k, j)) p) (orFormula (phi, negFormula j)) u0

and squeeze i a phi u =
  let j = freshName "ι" in
  transport j (act0 i (orFormula (dim i, dim j)) a) (orFormula (phi, dim i)) u

and hcomp t r u u0 = let i = freshName "ι" in homcom t r i (app (u, dim i)) u0

and contr t p r ts = incr c_contr;
  let i = freshName "ι" in let g = vsnd p in
  let ts' = System.mapi (fun mu u -> strict_face (appFormula (app (upd mu g, u)) (dim i))) ts in
  homcom t r i (VSystem ts') (vfst p)

and idEquiv t =
  pairv (idfun t) (VLam (t, (freshName "y", fun y ->
    pairv (pairv y (idp y))
      (VLam (fiber t t (idfun t) y, (freshName "u", fun u ->
        let (_, p) = eta u in
        VPLam (VLam (VI, (freshName "i", fun i ->
          pairv (appFormula p (VNeg i))
            (VPLam (VLam (VI, (freshName "j", fun j ->
              appFormula p (VOr (VNeg i, j)))))))))))))))

and invEquiv t1 t2 w =
  let f = vfst w in
  let iseq = vsnd w in
  let g = VLam (t2, (freshName "x", fun x -> vfst (vfst (app (iseq, x))))) in
  pairv g (VLam (t1, (freshName "y", fun y ->
    let fy = app (f, y) in
    let ret = VPLam (VLam (VI, (freshName "j", fun j ->
      vfst (appFormula (app (vsnd (app (iseq, fy)), pairv y (idp fy))) j)))) in
    pairv (pairv fy ret)
      (VLam (fiber t2 t1 g y, (freshName "u", fun u ->
        let (x, p) = eta u in
        let sec_x = vsnd (vfst (app (iseq, x))) in
        let kid = freshName "k" in
        let q = VPLam (VLam (VI, (kid, fun k ->
          hcomp t2 (orFormula (k, negFormula k))
            (VLam (VI, (freshName "l", fun l ->
              VSystem (mkSystem [
                (Env.singleton kid Zero, strict_face fy);
                (Env.singleton kid One, strict_face (appFormula sec_x l))
              ]))))
            (app (f, appFormula p (VNeg k)))))) in
        VPLam (VLam (VI, (freshName "i", fun i ->
          pairv (appFormula q i)
            (VPLam (VLam (VI, (freshName "j", fun j ->
              appFormula p j)))))))))))))

and idtoeqv i e =
  incr c_idtoeqv;
  let h = ((ident_hash i * 65599) lxor (val_hash e)) land (idtoeqv_cache_size - 1) in
  let (i', e', r) = idtoeqv_cache.(h) in
  if i == i' && e == e' then r else
  let res =
  burn ();
  if not (mem i e) then idEquiv e else
  let a_base = act0 i vzero e in
  let make_idtoeqv () =
    let d = !ivar_depth in
    let supp_e = lazy (IdentSet.remove i (get_support e)) in
    let full = lazy (at_depth d (fun () -> transport i (equiv a_base e) vzero (idEquiv a_base))) in
    let fwd = VLam (a_base, (freshName "x", fun x -> transport i e vzero x)) in
    let iseq = lazy (
      VLam (act0 i vone e, (freshName "y", fun y ->
        let supp_y = lazy (IdentSet.union (Lazy.force supp_e) (get_support y)) in
        let ctr =
          mk_lazy_snd (ref None)
            (transport i (act0 i (VNeg (dim i)) e) vzero y)
            (lazy (at_depth d (fun () -> vsnd (vfst (app (vsnd (Lazy.force full), y))))))
            supp_y
        in
        mk_lazy_snd (ref None)
          ctr
          (lazy (at_depth d (fun () -> vsnd (app (vsnd (Lazy.force full), y)))))
          supp_y)))
    in
    mk_lazy_snd (ref None) fwd iseq supp_e
  in
  match e with
  | VPLam (VLam (_, (_, f))) -> idtoeqv i (f (Var (i, VI)))
  | VAppFormula (f, _) -> idtoeqv i f
  | VGlue _ | VApp (VApp (VGlue _, _), VSystem _) ->
  begin
    let (a, sys) = match e with
      | VApp (VApp (VGlue a, _), VSystem sys) -> (a, sys)
      | VGlue a -> (a, System.empty)
      | _ -> (e, System.empty) in
    let e0 = ref None in
    let e1 = ref None in
    System.iter (fun mu f ->
      if Env.cardinal mu = 1 then
        match Env.find_opt i mu with
        | Some Zero -> e0 := Some (force_face f)
        | Some One  -> e1 := Some (force_face f)
        | _ -> ()
    ) sys;
    match !e0, !e1 with
    | Some v0, Some v1 when not (mem i a) && is_idEquiv a (vsnd v0) && not (is_idEquiv a (vsnd v1)) ->
      invEquiv (vfst v1) a (vsnd v1)
    | None, Some v1 when not (mem i a) && not (is_idEquiv a (vsnd v1)) ->
      invEquiv (vfst v1) a (vsnd v1)
    | Some v0, None when not (mem i a) -> vsnd v0
    | Some v0, Some v1 when not (mem i a) && is_idEquiv a (vsnd v1) -> vsnd v0
    | None, Some v1 when not (mem i a) && is_idEquiv a (vsnd v1) -> vsnd v1
    | _, _ -> make_idtoeqv ()
  end
  | VKan _ -> idEquiv e
  | VCoequ (a, b, f, g) ->
    if not (mem i a) && not (mem i b) && not (mem i f) && not (mem i g) then idEquiv e
    else make_idtoeqv ()
  | _ -> make_idtoeqv ()
  in
  idtoeqv_cache.(h) <- (i, e, res);
  res

and is_idfun t v =
  let h = (val_hash v) land (is_idfun_cache_size - 1) in
  let (v', r) = is_idfun_cache.(h) in
  if v == v' then r else
  let res = match v with
  | VLam (_, (p, f)) ->
    let x = Var (p, t) in
    let run () = match f x with Var (q, _) when p = q -> true | _ -> false in
    begin match t with VI -> at_depth (!ivar_depth + 1) (fun () -> run ()) | _ -> run () end
  | _ -> false
  in
  is_idfun_cache.(h) <- (v, res);
  res

and is_idEquiv t v = is_idfun t (vfst v)

(* A lazy face keeps the old support plus names the callback adds.
   That set is a superset: act and the constant-tube test may skip
   the shortcut, and they do not drop a name the value still has.
   eager rebuilds the support after the callback, for transport and
   eliminators whose result names are not known up front. *)
and walk ?(eager=false) ?(extra=IdentSet.empty) f r = function
  | VSystem ts ->
    System.mapi (fun mu (_, supp, lz) ->
      if eager then strict_face (f (upd mu (Lazy.force lz)))
      else mk_face (IdentSet.union extra supp) (lazy (f (upd mu (Lazy.force lz))))) ts
  | t ->
    let base = IdentSet.union extra (get_support t) in
    mkSystem (List.map (fun mu ->
      (mu, if eager then strict_face (upd mu (f (app (upd mu t, VRef vone))))
           else mk_face (drop_face mu base) (lazy (upd mu (f (app (upd mu t, VRef vone)))))))
      (solve r One))

and structural_homcom motive r_comp i u_comp u0_comp t =
  match app (motive, VRef vone) with

  | VPi (t', (p', b')) ->
    let walked = walk (fun v -> v) r_comp u_comp in
    VLam (t', (fresh p', fun y -> homcom (b' y) r_comp i
    (VSystem (map_face (fun v -> app (v, y)) walked)) (app (u0_comp, y))))

  | VSig (t', (_, b')) as t_sig ->
    let base1 = vfst u0_comp in
    if !ivar_depth = 0 && discrete_constant t' base1 && discrete_constant (b' base1) (vsnd u0_comp) then
      VPair (ref None, base1, vsnd u0_comp)
    else let k = freshName "κ" in
    let sys1 = walk ~extra:(IdentSet.singleton k) (vfst >> act0 i (dim k)) r_comp u_comp in
    let v1 = hfill t' r_comp k (VSystem sys1) base1 in
    let d = !ivar_depth in
    mk_lazy_snd (ref None) (v1 vone)
      (lazy (at_depth d (fun () ->
        let sys2 = walk vsnd r_comp u_comp in
        comp (v1 >> b') r_comp i (VSystem sys2) (vsnd u0_comp))))
      (lazy (IdentSet.union (get_support t_sig) (IdentSet.union (get_support r_comp) (IdentSet.union (IdentSet.remove i (get_support u_comp)) (get_support u0_comp)))))

  | VApp (VApp (VPathP t', v), w) ->
    let j = freshName "ι" in
    let walked = walk (fun v' -> v') r_comp u_comp in
    VPLam (VLam (VI, (j, fun j ->
      incr c_path_body; if !Term.in_support > 0 then incr c_path_body_sup;
      homcom (appFormula t' j) (orFormula (r_comp, orFormula (j, negFormula j))) i
          (VSystem (unionSystem (map_face (flip appFormula j) walked)
                   (unionSystem (border (solve j One)  w)
                                (border (solve j Zero) v))))
          (appFormula u0_comp j))))

  | _ -> VHComp (t, r_comp, VLam (VI, (i, fun j -> VSystem (walk ~extra:(get_support j) (act0 i j) r_comp u_comp))), u0_comp)

and homcom t r i u u0 =
  incr c_homcom; if !Term.in_support > 0 then incr c_homcom_sup;
  match r with
  | r when orEq r vone -> app (act0 i vone u, VRef vone)
  | _ ->
  let sys = match u with VSystem s -> s | _ -> System.empty in
  if solve r One = [] && System.is_empty sys then u0 else
  match t, r, u, u0 with

  (* hcomp (Π (x : A), B x) φ u u₀ ~> λ (x : A), hcomp (B x) φ (λ (i : I), [φ → u i 1=1 x]) (u₀ x) *)

  | VPi (t, (x, b)), _, _, _ ->
    let sys = walk (fun v -> v) r u in
    VLam (t, (fresh x, fun y -> homcom (b y) r i (VSystem (map_face (fun v -> app (v, y)) sys)) (app (u0, y))))

  (* hcomp (Σ (x : A), B x) φ u u₀ ~>
     hfill A φ (λ (k : I), [(r = 1) → (u k 1=1).1]) u₀.1 1, comp (λ i, B (hfill A φ (λ (k : I), [(r = 1) → (u k 1=1).1]) u₀.1 i)) φ
               (λ (k : I), [(r = 1) → (u k 1=1).2]) u₀.2 *)

  | VSig (t', (_, b)) as t_sig, _, _, _ ->
    let base1 = vfst u0 in
    (* Closed ℤ is a pair of a boolean and a numeral. Both hfill and the
       second comp would walk every face before trusting that pair. *)
    if !ivar_depth = 0 && discrete_constant t' base1 && discrete_constant (b base1) (vsnd u0) then
      VPair (ref None, base1, vsnd u0)
    else let k = freshName "κ" in
    let sys1 = walk ~extra:(IdentSet.singleton k) (vfst >> act0 i (dim k)) r u in
    let v1 = hfill t' r k (VSystem sys1) base1 in
    let d = !ivar_depth in
    mk_lazy_snd (ref None) (v1 vone)
      (lazy (at_depth d (fun () ->
        let sys2 = walk vsnd r u in
        comp (v1 >> b) r i (VSystem sys2) (vsnd u0))))
      (lazy (IdentSet.union (get_support t_sig) (IdentSet.union (get_support r) (IdentSet.union (IdentSet.remove i (get_support u)) (get_support u0)))))

  (* hcomp (PathP A v w) φ u u₀ stays deferred until applied in appFormula *)

  | VApp (VApp (VPathP t, v), w), _, _, _ ->
    let j = freshName "ι" in
    let walked = walk (fun v -> v) r u in
    VPLam (VLam (VI, (j, fun j ->
      incr c_path_body; if !Term.in_support > 0 then incr c_path_body_sup;
      homcom (appFormula t j) (orFormula (r, orFormula (j, negFormula j))) i
          (VSystem (unionSystem (map_face (flip appFormula j) walked)
                   (unionSystem (border (solve j One)  w)
                                (border (solve j Zero) v))))
          (appFormula u0 j))))

  (* hcomp U φ E A ~> Glue A φ [(φ = 1) → (E 1 1=1, idtoeqvⁱ (E -i 1=1))] *)

  | VKan _, r, _, u0 when orEq r vzero -> u0
  | VKan _, r, u, _ when orEq r vone ->
    begin match u with
    | VSystem ts -> (match System.choose_opt ts with Some (_, f) -> force_face f | None -> VKan Z.zero)
    | _ -> app (u, VRef vone)
    end
  | VKan _, r, u, u0 ->
    if is_constant_path i u then u0 else
    app (VApp (VGlue u0, r), VSystem (walk (fun e ->
      if is_constant_path i e then pairv e (idEquiv e)
      else pairv (act0 i vone e) (idtoeqv i (act0 i (VNeg (dim i)) e))) r u))

  (* hcompⁱ Glue [ψ ↦ u] u₀ = glue [φ ↦ t₁] a₁ : G, G = Glue [φ ↦ (T,w)] A, t₁ = u(i/1) : T, a₁ = unglue u(i/1) : A, glue [φ ↦ t₁] a1 = t₁ : T *)

  | VApp (VApp (VGlue a, phi), VSystem t), _, VSystem u, _ ->
    let tf = System.map force_face t in
    let uf = System.map force_face u in
    let ts = System.map (fun (t, w) -> (t, w, hfill t r i (VSystem u) u0)) (System.map eta tf) in
    let t1 = System.map (fun (tt, w, x) -> pairv tt (pairv w (x vone))) ts in
    let a1 = homcom a (orFormula (r, phi)) i (VSystem (lift (unionSystem
      (System.map (fun (_, w, x) -> app (vfst w, x (dim i))) ts)
      (System.map (unglue phi (VSystem t)) uf)))) (unglue phi (VSystem t) u0) in
    glue phi (VSystem (lift t1)) a1

  (* hcompⁱ (W (x : A), B) [φ ↦ sup a f] (sup a₀ f₀) = sup (hcompⁱ A [φ ↦ a] a₀) (hcompⁱ (B(v) → W) [φ ↦ f] f₀), v = hcomp-Fillⁱ A [φ ↦ a] a₀ *)

  | W (t, (x, b)), _, VSystem u, VApp (VApp (VSup (_, b'), a0), f0) when System.for_all (fun _ f -> isSup (force_face f)) u ->
    let u' = System.map (fun f -> extSup (force_face f)) u in
    let a' = hfill t r i (VSystem (lift (System.map fst u'))) a0 in
    let a1 = a' vone in let j = freshName "ι" in let y = freshName "b" in
    let f1 = homcom (implv (b a1) (W (t, (x, b)))) r i
      (VSystem (lift (System.map (fun (a, f) -> VLam (act0 i vone a, (y, fun y ->
          app (f, transport j (b (act0 i (orFormula (negFormula (dim j), dim i)) a)) vzero y)))) u')))
      (VLam (b a1, (y, fun y -> app (f0, transport j (b (a' (VNeg (dim j)))) vzero y)))) in
    VApp (VApp (VSup (t, b'), a1), f1)

  (* hcompⁱ (♭ A) [φ ↦ ♭-unit u] (♭-unit u₀) = ♭-unit (hcompⁱ A [φ ↦ u] u₀) *)

  | VFla t, _, VSystem u, VFlaUnit u0 when System.for_all (fun _ f -> isFlaUnit (force_face f)) u -> VFlaUnit (homcom t r i (VSystem (map_face extFlaUnit u)) u0)

  (* hcompⁱ (op-mod A) [φ ↦ op-in u] (op-in u₀) = op-in (hcompⁱ A [φ ↦ u] u₀) *)

  | VOp t, _, VSystem u, VOpIntro u0 when System.for_all (fun _ f -> isOpIntro (force_face f)) u ->
    op_intro (homcom t r i (VSystem (map_face extOpIntro u)) u0)

  (* hcompⁱ (Π (x :_μ A), B) φ u u₀ *)

  | VModalPi (mu, t', (x, b)), _, _, _ ->
    let x_id = fresh x in
    let walked = walk (fun v -> v) r u in
    VModalLam (mu, t', (x_id, fun v ->
      homcom (b v) r i (VSystem (map_face (fun f -> app (f, v)) walked)) (app (u0, v))))

  (* hcompⁱ (HomP P v w) φ u u₀ *)

  | VApp (VApp (VExt p, v0), w0), _, _, _ ->
    let j = freshName "τ" in
    let walked = walk (fun v -> v) r u in
    VDLam (VLam (VD1, (j, fun x ->
      if dOrEq x vzero_d then v0 else
      if dOrEq x vone_d then w0 else
      homcom (dapp p x) r i (VSystem (map_face (fun f -> dapp f x) walked)) (dapp u0 x))))

  (* hcompⁱ (ℑ A) [φ ↦ ℑ-unit u] (ℑ-unit u₀) = ℑ-unit (hcompⁱ A [φ ↦ u] u₀) *)

  | VIm t, _, VSystem u, VInf u0 when System.for_all (fun _ f -> isInf (force_face f)) u -> VInf (homcom t r i (VSystem (map_face extInf u)) u0)

  (* In an empty interval context, CCHM canonicity puts a fibrant ℕ/𝟐/𝟏
     in constructor form, and each face agrees with the base at i = 0.
     The local hcomp dimension is not part of this depth. Faces of a
     discrete closed composition are the same constructor as the base,
     so a numeral is the base's constructor spine and is not inspected.
     Successors of a neutral still peel via VPred; only a numeral, whose
     recursive predecessor composition is that numeral, is returned as-is. *)

  | VUnit, _, _, VStar when !ivar_depth = 0 -> VStar
  | VBool, _, _, (VFalse | VTrue) when !ivar_depth = 0 -> u0
  | VNat, _, _, VZero when !ivar_depth = 0 -> VZero
  | VNat, _, _, VSucc _ when !ivar_depth = 0 && nat_numeral u0 -> u0
  | VNat, _, VSystem u, VSucc u0 when !ivar_depth = 0 ->
    VSucc (homcom VNat r i (VSystem (map_face pred_face u)) u0)

  (* hcompⁱ 1 [φ ↦ ★] ★ = ★ *)

  | VUnit, _, VSystem u, VStar when System.for_all (fun _ f -> isStar (force_face f)) u -> VStar

  (* hcompⁱ 2 [φ ↦ 0₂] 0₂ = 0₂ *)

  | VBool, _, VSystem u, VFalse when System.for_all (fun _ f -> isFalse (force_face f)) u -> VFalse

  (* hcompⁱ 2 [φ ↦ 1₂] 1₂ = 1₂ *)

  | VBool, _, VSystem u, VTrue when System.for_all (fun _ f -> isTrue (force_face f)) u -> VTrue

  (* hcompⁱ N [φ ↦ 0] 0 = 0 *)

  | VNat, _, VSystem u, VZero when System.for_all (fun _ f -> isZero (force_face f)) u -> VZero

  (* hcompⁱ N [φ ↦ S u] (S u₀) = S (hcompⁱ N [φ ↦ u] u₀) *)

  | VNat, _, VSystem u, VSucc u0 when System.for_all (fun _ f -> isSucc (force_face f)) u -> VSucc (homcom VNat r i (VSystem (map_face extSucc u)) u0)

  (* hcompⁱ (ind-nat C z s n) φ u u₀ = ind-nat C′ z′ s′ n *)

  | VApp (VIndNat (c, z, s), _), r, u, u0 ->
    (match app (c, VRef vone) with VPre _ | VKan _ ->
      let k = freshName "κ" in
      let n_fill = hfill VNat r i u u0 in
      let tj j = app (c, n_fill j) in
      comp tj r k (VSystem (walk ~eager:true (fun u -> app (VIndNat (c, z, s), u)) r u)) (app (VIndNat (c, z, s), u0))
    | _ -> structural_homcom c r i u u0 t)

  (* Closed disc and coequ. With no free interval variable the base
     constructor is the composition, so hubs, spokes, and resp faces
     are not entered. A discrete point is already that composition.
     A non-canonical point is a homcom on its type, read off base and
     ι₂ faces only. Open terms keep the for_all rules below. *)

  | VDisc (s, a), _, VSystem u, VBase (_, _, point) when !ivar_depth = 0 ->
    let point' =
      if discrete_constant a point then point
      else homcom a r i (VSystem (map_face (disc_point point) u)) point
    in
    VBase (s, a, point')

  | VCoequ (a, b, f, g), _, VSystem u, VIota2 (_, _, _, _, point) when !ivar_depth = 0 ->
    let point' =
      if discrete_constant b point then point
      else homcom b r i (VSystem (map_face (coequ_point point) u)) point
    in
    VIota2 (a, b, f, g, point')

  (* hcompⁱ (Coequ A B f g) [φ ↦ ι₂ u] (ι₂ u₀) = ι₂ (hcompⁱ B [φ ↦ u] u₀) *)

  | VCoequ (a, b, f, g), _, VSystem u, VIota2 (_, _, _, _, u0) when System.for_all (fun _ f -> isIota2 (force_face f)) u ->
    let sys = map_face (fun v -> match v with VIota2 (_, _, _, _, b0) -> b0 | _ -> v) u in
    VIota2 (a, b, f, g, homcom b r i (VSystem sys) u0)

  (* hcompⁱ (Coequ A B f g) [φ ↦ resp a j] (resp a₀ j) = resp (hcompⁱ A [φ ↦ a] a₀) j *)

  | VCoequ (a, b, f, g), _, VSystem u, VAppFormula (VResp (_, _, _, _, u0), r) when System.for_all (fun _ f -> isRespFormula (force_face f)) u ->
    VAppFormula (VResp (a, b, f, g, homcom a r i (VSystem (map_face extRespFormula u)) u0), r)

  (* hcompⁱ (Disc S A) [φ ↦ base a] (base a₀) = base (hcompⁱ A [φ ↦ a] a₀) *)

  | VDisc (s, a), _, VSystem u, VBase (_, _, u0) when System.for_all (fun _ f -> isBase (force_face f)) u -> VBase (s, a, homcom a r i (VSystem (map_face extBase u)) u0)

  (* hcompⁱ (Disc S A) [φ ↦ hub f] (hub f₀) = hub (hcompⁱ (S → Disc S A) [φ ↦ f] f₀) *)

  | VDisc (s, a), _, VSystem u, VHub (_, _, f0) when System.for_all (fun _ f -> isHub (force_face f)) u -> VHub (s, a, homcom (implv s (VDisc (s, a))) r i (VSystem (map_face extHub u)) f0)

  (* hcompⁱ (Disc S A) [φ ↦ spoke f y j] (spoke f₀ y₀ j) = spoke (hcompⁱ (S → Disc S A) [φ ↦ f] f₀) (hcompⁱ S [φ ↦ y] y₀) j *)

  | VDisc (s, a), _, VSystem u, VAppFormula (VSpoke (_, _, f, y), r) when System.for_all (fun _ f -> isSpokeFormula (force_face f)) u ->
    VAppFormula (VSpoke (s, a, homcom (implv s (VDisc (s, a))) r i (VSystem (map_face (fun v -> fst (extSpokeFormula v)) u)) f,
                               homcom s r i (VSystem (map_face (fun v -> snd (extSpokeFormula v)) u)) y), r)

  (* Open disc, after the uniform projections above. A face that is not
     the cap's constructor blocks the composition. conv of that mismatch
     forces every face. Neutral caps keep the constant-tube rule. *)

  | VDisc _, _, _, (VBase _ | VHub _ | VSpoke _ | VAppFormula (VSpoke _, _)) ->
    VHComp (t, r, VLam (VI, (i, fun j -> VSystem (walk ~extra:(get_support j) (act0 i j) r u))), u0)

  (* hcompⁱ A [φ ↦ u₀] u₀ = u₀. The stored set is read before any face runs. *)

  (* A stored set is a superset, so a hit only means the face might
     use i. Force that face and read the value. A miss is exact enough
     to skip the walk; conv still forces the face. *)
  | _, _, VSystem u, _ when
      System.for_all (fun mu (_, supp, lz) ->
        if not (IdentSet.mem i supp) then conv (upd mu u0) (Lazy.force lz)
        else let v = Lazy.force lz in
          not (IdentSet.mem i (get_support v)) && conv (upd mu u0) v) u -> u0

  (* hcompⁱ 𝟎 [φ ↦ u] u₀ = u₀ *)

  | VEmpty, _, _, _ -> u0

  (* Fallback: return a stuck VHComp if no specific reduction rule matches.
     This represents a composition that cannot be simplified further at this stage. *)
  | _, _, _, _ -> VHComp (t, r, VLam (VI, (i, fun j -> VSystem (walk ~extra:(get_support j) (act0 i j) r u))), u0)

and comp t r i u u0 =
  let j = freshName "ι" in
  let tj = t (dim j) in
  if not (mem j tj) then homcom (t vone) r i u u0 else
  let extra = IdentSet.add i (IdentSet.remove j (get_support tj)) in
  homcom (t vone) r i (VSystem (walk ~extra (transport j (t (orFormula (dim i, dim j))) (dim i)) r u))
    (transport j (t (dim j)) vzero u0)

and hfill t r i u u0 =
  if !ivar_depth = 0 && discrete_constant t u0 then fun _ -> u0
  else fun j -> let k = freshName "κ" in
  let img = andFormula (dim k, j) in
  homcom t (orFormula (negFormula j, r)) k
    (VSystem (unionSystem (walk ~extra:(get_support img) (act0 i img) r u)
      (border (solve j Zero) u0))) u0

and ouc v = match v, inferV v with
  | _, VSub (_, phi, u) when orEq phi vone -> app (u, VRef vone)
  | VApp (VInc _, v), _ -> v
  | _, t -> match t with VSub _ -> VOuc v | _ -> v

and fiber t1 t2 f y = VSig (t1, (freshName "a", fun x -> pathv (idp t2) (app (f, x)) y)) (* left fiber *)

and isContr t = let x = freshName "x" in let y = freshName "y" in VSig (t, (x, fun x -> VPi (t, (y, fun y -> pathv (idp t) x y))))

and isEquiv t1 t2 f = VPi (t2, (freshName "b", isContr << fiber t1 t2 f))
and equiv t1 t2 = VSig (implv t1 t2, (freshName "f", isEquiv t1 t2))
and equivSingl t0 = VSig (inferV t0, (freshName "T", fun t -> equiv t t0))
and equivPtSingl t0 = VSig (inferV t0, (freshName "T", fun t -> prodv (equiv t t0) t))

and closByValMode ctx mu p t e =
  let captured = !ivar_depth in
  fun v -> traceClos e p v;
  let ctx' = match v with
  | Var (x, vt) -> if ctx_mem x ctx then ctx else upLocal ctx x vt v
  | _           -> ctx in
  let d = match t, v with
    | VI, Var (_, VI) -> max !ivar_depth (captured + 1)
    | VI, VDir _ -> captured
    | _ -> max !ivar_depth captured in
  at_depth d (fun () -> eval (upLocalMode ctx' mu p t v) e)

and closByVal ctx p t e = closByValMode ctx MId p t e

and app (v, x) =

  let h0 = (((val_hash v) * 65599) lxor (val_hash x)) land (app_cache_size - 4) in
  let h1 = h0 + 1 in
  let h2 = h0 + 2 in
  let h3 = h0 + 3 in
  let (v0, x0, r0) = app_cache.(h0) in
  if v == v0 && x == x0 then (incr app_hits; r0) else
  let (v1, x1, r1) = app_cache.(h1) in
  if v == v1 && x == x1 then (incr app_hits; r1) else
  let (v2, x2, r2) = app_cache.(h2) in
  if v == v2 && x == x2 then (incr app_hits; r2) else
  let (v3, x3, r3) = app_cache.(h3) in
  if v == v3 && x == x3 then (incr app_hits; r3) else
  let res =
  begin
    incr app_misses;
    burn ();
    match v, x with

  (* J A C a φ a (ref a) ~> φ *)

  | VApp (VApp (VApp (VApp (VJ _, _), _), f), _), VRef _ -> f

  (* Glue A 1 u ~> (u 1=1).1 *)

  | VApp (VGlue _, phi), u when orEq phi vone -> vfst (app (u, VRef vone))
  | VTransp (p, i), u0 -> transp p i u0
  | VSystem ts, x -> reduceSystem ts x
  | VLam (_, (_, f)), v -> f v
  | VModalLam (_, _, (_, f)), v -> f v
  | VInc (t, r), v -> inc t r v

  (* ind₁ C x ★ ~> x *)

  | VApp (VIndUnit _, x), VStar -> x

  (* ind₂ C a b 0₂ ~> a *)

  | VApp (VApp (VIndBool _, a), _), VFalse -> a

  (* ind₂ C a b 1₂ ~> b *)

  | VApp (VApp (VIndBool _, _), b), VTrue -> b

  (* indᵂ A B C g (sup A B x f) ~> g x f (λ (b : B x), indᵂ A B C g (f b)) *)

  | VApp (VIndW (a, b, c), g), VApp (VApp (VSup (_, _), x), f) ->
    app (app (app (g, x), f),
      VLam (app (b, x), (freshName "b", fun y ->
        app (VApp (VIndW (a, b, c), g), app (f, y)))))

  (* ind-nat C z s 0 ~> z *)

  | VIndNat (_, z, _), VZero -> z

  (* ind-nat C z s (succ n) ~> s n (app (VIndNat (c, z, s), n)) *)

  | VIndNat (c, z, s), VSucc n -> app (app (s, n), app (VIndNat (c, z, s), n))

  (* ind-ℑ A B f (ℑ-unit a) ~> f a *)

  | VApp (VIndIm _, f), VInf a -> app (f, a)
  | VApp (VIndFla _, f), VFlaUnit a -> app (f, a)
  | VApp (VIndIm (a, b), f), VHComp (_, r, u, u0) ->
    let g x = app (VApp (VIndIm (a, b), f), x) in
    let i = freshName "ι" in let k = freshName "κ" in
    comp (fun j -> VIm (app (b, hfill (VIm a) r i (app (u, dim i)) u0 j))) r k
      (VSystem (walk ~eager:true g r (app (u, dim k)))) (g u0)

  (* ind-ℑ A B (λ _, b) x ~> b *)

  | VApp (VIndIm (a, b), VLam (t, (x, g))), v -> let u = g (Var (x, t)) in
    if mem x u then VApp (VApp (VIndIm (a, b), VLam (t, (x, g))), v) else u
  | VApp (VIndFla (a, b), VLam (t, (x, g))), v -> let u = g (Var (x, t)) in
    if mem x u then VApp (VApp (VIndFla (a, b), VLam (t, (x, g))), v) else u

  (* ind-nat C z s (hcomp Nat r u u0) ~> ... *)

  | VIndNat (c, _, _) as ind, VHComp (t, r, sys, u0) ->
    let g_ind v = app (ind, v) in
    let iota = freshName "iota" in
    let kappa = freshName "kappa" in
    let tj = if is_constant_motive c then let v = app (c, VZero) in fun _ -> v
             else fun j -> app (c, hfill t r iota (app (sys, dim iota)) u0 j) in
    comp tj r kappa (VSystem (walk ~extra:(get_support ind) g_ind r (app (sys, dim kappa)))) (g_ind u0)

  (* coequ-ind A B f g X i rho (ι₂ b) ~> i b *)

  | VIndCoequ (_, _, _, _, _, i, _), VIota2 (_, _, _, _, b0) ->
    app (i, b0)

  (* coequ-ind A B f g X i rho (resp a @ r) ~> rho a @ r *)

  | VIndCoequ (_, _, _, _, _, _, rho), VAppFormula (VResp (_, _, _, _, a), r) ->
    appFormula (app (rho, a)) r
  | VIndCoequ (_, _, _, _, _, _, rho), VResp (_, _, _, _, a) ->
    app (rho, a)

  (* coequ-ind A B f g X i rho (hcomp A' r u u0) ~> ... *)

  | VIndCoequ (_, _, _, _, x, _, _) as ind, VHComp (t, r, sys, u0) ->
    let g_ind v = app (ind, v) in
    let iota = freshName "iota" in
    let kappa = freshName "kappa" in
    let tj = if is_constant_motive x then let v = app (x, VHole) in fun _ -> v
             else fun j -> app (x, hfill t r iota (app (sys, dim iota)) u0 j) in
    comp tj r kappa (VSystem (walk ~extra:(get_support ind) g_ind r (app (sys, dim kappa)))) (g_ind u0)

  | VIndDisc (_, _, _, nc, _, _), VBase (_, _, v) -> app (nc, v)

  | VIndDisc (s, a, x, nc, nh, ns), VHub (_, _, f) ->
    let nF = VLam (s, (freshName "s", fun v -> app (VIndDisc (s, a, x, nc, nh, ns), app (f, v)))) in
    app (app (nh, f), nF)

  | VIndDisc (s, a, x, nc, nh, ns), VAppFormula (VSpoke (_, _, f, y), r) ->
    let nF = VLam (s, (freshName "s", fun v -> app (VIndDisc (s, a, x, nc, nh, ns), app (f, v)))) in
    appFormula (app (app (app (ns, f), nF), y)) r

  | VIndDisc (s, a, x, nc, nh, ns), VSpoke (_, _, f, _) ->
    let nF = VLam (s, (freshName "s", fun v -> app (VIndDisc (s, a, x, nc, nh, ns), app (f, v)))) in
    app (app (nh, f), nF)

  | VIndDisc (_, _, x', _, _, _) as ind, VHComp (t, r, sys, u0) ->
    let g_ind v = app (ind, v) in
    let iota = freshName "iota" in
    let kappa = freshName "kappa" in
    let tj = if is_constant_motive x' then let v = app (x', VHole) in fun _ -> v
             else fun j -> app (x', hfill t r iota (app (sys, dim iota)) u0 j) in
    comp tj r kappa (VSystem (walk ~extra:(get_support ind) g_ind r (app (sys, dim kappa)))) (g_ind u0)

  | f, x -> VApp (f, x) end in
  app_cache.(h3) <- app_cache.(h2);
  app_cache.(h2) <- app_cache.(h1);
  app_cache.(h1) <- app_cache.(h0);
  app_cache.(h0) <- (v, x, res);
  res

and evalSystem ctx = bimap (getRho ctx) (fun mu t -> delay_eval (faceEnv mu ctx) t)



and appFormulaE ctx e i = eval ctx (EAppFormula (e, i))

and inferV v = traceInferV v; match v with
  | VPi (t, (x, f)) -> inferVTele (if !Options.impredicativity then impred else imax) t x f
  | VSig (t, (x, f)) | W (t, (x, f)) -> inferVTele imax t x f
  | VLam (t, (x, f)) -> VPi (t, (x, fun x -> inferV (f x)))
  | VPLam (VLam (VI, (_, g))) -> let t = VLam (VI, (freshName "ι", g >> inferV)) in
    VApp (VApp (VPathP (VPLam t), g vzero), g vone)
  | Var (_, t)               -> t
  | VFst e                   -> fst (extSigG (inferV e))
  | VSnd e                   -> let (_, (_, g)) = extSigG (inferV e) in g (vfst e)
  | VApp (VTransp (p, _), _) -> appFormula p vone
  | VApp (f, x)              ->
  begin match inferV f with
    | VPartialP (t, _) -> app (t, x)
    | VPi (_, (_, g)) | VModalPi (_, _, (_, g)) -> g x
    | v -> raise (Internal (ExpectedPi (rbV v)))
  end
  | VAppFormula (f, x)       ->
    let (p, _, _) = extPathP (inferV f) in
    appFormula p x

  | VRef v                   -> VApp (VApp (VId (inferV v), v), v)
  | VPre n                   -> VPre (Z.succ n)
  | VKan n                   -> VKan (Z.succ n)
  | VI                       -> VPre Z.zero
  | VInc (t, i)              -> inferInc t i
  | VOuc v                   ->
  begin match inferV v with
    | VSub (t, _, _) -> t
    | _ -> raise (Internal (ExpectedSubtype (rbV v)))
  end
  | VId v -> let n = extSet (inferV v) in implv v (implv v (VPre n))
  | VJ v -> inferJ v (inferV v)
  | VPathP p -> let (_, _, v) = freshDim () in let t = inferV (appFormula p v) in
    let v0 = appFormula p vzero in let v1 = appFormula p vone in implv v0 (implv v1 t)
  | VDir _ | VOr _ | VAnd _ | VNeg _ -> VI
  | VTransp (p, _) -> implv (appFormula p vzero) (appFormula p vone)
  | VHComp (t, _, _, _) -> t
  | VSub (t, _, _) -> VPre (extSet (inferV t))
  | VPartialP (VSystem ts, _) ->
  begin match System.choose_opt ts with
    | Some (_, f) -> VPre (extSet (inferV (force_face f)))
    | None        -> VPre Z.zero
  end
  | VPartialP (t, _) -> inferV (inferV t)
  | VSystem ts -> VPartialP (VSystem (map_face inferV ts), getFormulaV ts)
  | VGlue t -> inferGlue t
  | VGlueElem (r, u, a) -> inferGlueElem r u (inferV a)
  | VUnglue (_, _, b) -> let (t, _, _) = extGlue (inferV b) in t
  | VEmpty | VUnit | VBool | VNat -> VKan Z.zero
  | VStar -> VUnit | VFalse -> VBool | VTrue -> VBool | VZero -> VNat
  | VSucc n -> if conv (inferV n) VNat then VNat else raise (Internal (InferError (rbV v)))
  | VPred n -> if conv (inferV n) VNat then VNat else raise (Internal (InferError (rbV v)))
  | VIndNat (c, _, _) ->
    let x = freshName "x" in
    VPi (VNat, (x, fun x -> app (c, x)))
  | VIndEmpty t -> implv VEmpty t
  | VIndUnit t -> recUnit t
  | VIndBool t -> recBool t
  | VSup (a, b) -> inferSup a b
  | VIndW (a, b, c) -> inferIndW a b c
  | VIm t -> inferV t
  | VInf v -> VIm (inferV v)
  | VJoin v -> extIm (inferV v)
  | VIndIm (a, b) -> inferIndIm a b
  | VFla t -> inferV t
  | VFlaUnit v -> VFla (inferV v)
  | VFlaCounit v -> extFla (inferV v)
  | VIndFla (a, b) -> inferIndFla a b
  | VModalPi (_, t, (x, f)) -> inferVTele (if !Options.impredicativity then impred else imax) t x f
  | VModalLam (mu, t, (x, f)) -> VModalPi (mu, t, (x, fun v -> inferV (f v)))
  | VOp t -> inferV t
  | VOpIntro v -> op_type (inferV v)
  | VOpElim v -> extOp (inferV v)
  | VD1 -> VPre Z.zero
  | VDDir _ | VDAnd _ | VDOr _ -> VD1
  | VExt p ->
    let v = Var (freshName "τ", VD1) in
    let t = inferV (dapp p v) in
    let v0 = dapp p vzero_d in let v1 = dapp p vone_d in implv v0 (implv v1 t)
  | VDApp (f, x) ->
    let (p, _, _) = extExt (inferV f) in
    dapp p x
  | VDLam (VLam (VD1, (_, g))) ->
    let t = VLam (VD1, (freshName "τ", g >> inferV)) in
    VApp (VApp (VExt (VDLam t), g vzero_d), g vone_d)
  | VDLam _ -> raise (Internal (InferError (rbV v)))
  | VCoequ (a, b, _, _) -> VKan (max (extSet (inferV a)) (extSet (inferV b)))
  | VIota2 (a, b, f, g, _) -> VCoequ (a, b, f, g)
  | VResp (a, b, f, g, c) ->
    let t = VCoequ (a, b, f, g) in
    let p = VPLam (VLam (VI, (freshName "i", fun _ -> t))) in
    VApp (VApp (VPathP p, VIota2 (a, b, f, g, app (f, c))), VIota2 (a, b, f, g, app (g, c)))
  | VIndCoequ (a, b, f, g, x, _, _) -> VPi (VCoequ (a, b, f, g), (freshName "z", fun z -> app (x, z)))
  | VDisc (s, a) -> VKan (max (extSet (inferV s)) (extSet (inferV a)))
  | VBase (s, a, _) -> VDisc (s, a)
  | VHub (s, a, _) -> VDisc (s, a)
  | VSpoke (s, a, f, y) ->
    let t = VDisc (s, a) in
    let p = VPLam (VLam (VI, (freshName "i", fun _ -> t))) in
    VApp (VApp (VPathP p, VHub (s, a, f)), app (f, y))
  | VIndDisc (s, a, x, _, _, _) -> VPi (VDisc (s, a), (freshName "z", fun z -> app (x, z)))
  | VPLam _ | VPair _ | VLazySnd _ | VHole -> raise (Internal (InferError (rbV v)))

and inferVTele g t x f =
  let run () = g (inferV t) (inferV (f (Var (x, t)))) in
  match t with VI -> at_depth (!ivar_depth + 1) run | _ -> run ()

and recUnit t = let x = freshName "x" in
  implv (app (t, VStar)) (VPi (VUnit, (x, fun x -> app (t, x))))

and recBool t = let x = freshName "x" in
  implv (app (t, VFalse)) (implv (app (t, VTrue))
    (VPi (VBool, (x, fun x -> app (t, x)))))

and recNat t = let x = freshName "x" in
  implv (app (t, VZero)) (implv (VPi (VNat, (freshName "n", fun n -> implv (app (t, n)) (app (t, VSucc n)))))
    (VPi (VNat, (x, fun x -> app (t, x)))))

and wtype a b = W (a, (freshName "x", fun x -> app (b, x)))

and inferSup a b = let t = wtype a b in let x = freshName "x" in
  VPi (a, (x, fun x -> implv (implv (app (b, x)) t) t))

and inferIndW a b c = let t = wtype a b in
  implv (VPi (a, (freshName "x", fun x ->
    VPi (implv (app (b, x)) t, (freshName "f", fun f ->
      implv (VPi (app (b, x), (freshName "b", fun b -> app (c, (app (f, b))))))
        (app (c, VApp (VApp (VSup (a, b), x), f))))))))
    (VPi (t, (freshName "w", fun w -> app (c, w))))

and inferIndIm a b =
  implv (VPi (a, (freshName "a", fun x -> VIm (app (b, inf x)))))
        (VPi (VIm a, (freshName "a", fun x -> VIm (app (b, x)))))

and inferIndFla a b =
  implv (VPi (a, (freshName "a", fun x -> VFla (app (b, flaunit x)))))
        (VPi (VFla a, (freshName "a", fun x -> VFla (app (b, x)))))

and inferInc t r = let a = freshName "a" in
  VPi (t, (a, fun v -> VSub (t, r, VSystem (border (solve r One) v))))

and inferGlue t = let (r, _, _) = freshDim () in let k = inferV t in
  VPi (VI, (r, fun r -> implv (partialv (equivSingl t) r) k))

and inferGlueElem r u t =
  VApp (VApp (VGlue t, r), VSystem (walk ~eager:true (fun v -> VPair (ref None, vfst v, vfst (vsnd v))) r u))

and inferJ v t =
  let x = freshName "x" in let y = freshName "y" in let pi = freshName "P" in let p = freshName "p" in
  let k = extSet t in
  let t = VPi (v, (x, fun x -> VPi (v, (y, fun y -> implv (idv v x y) (VPre k))))) in

  VPi (t, (pi, fun pi ->
    VPi (v, (x, fun x ->
      implv (app (app (app (pi, x), x), VRef x))
            (VPi (v, (y, fun y ->
              VPi (idv v x y, (p, fun p ->
                app (app (app (pi, x), y), p))))))))))

and evalField p v = match extByTag p v with
  | None   -> fst (getField p v (inferV v))
  | Some k -> k

and updTerm alpha = function
  | Exp e   -> Exp e
  | Lazy _ as l -> l
  | Value v -> Value (upd alpha v)

and faceEnv alpha ctx =
  let locals =
    Env.map (fun (p, te, t, v) -> (p, updTerm alpha te, updTerm alpha t, updTerm alpha v)) ctx.locals
    |> Env.fold (fun p dir -> Env.add p (Local, Exp EHole, Value VI, Value (VDir dir))) alpha in
  { ctx with locals }

and mk_acted_clos t x rho b =
  match t with
  | VI ->
    let captured = !ivar_depth in
    (x, fun x_val ->
      let d = match x_val with VDir _ -> captured | _ -> max !ivar_depth (captured + 1) in
      at_depth d (fun () -> act (Env.add x x_val rho) (b x_val)))
  | _ -> (x, fun x_val -> act (Env.add x x_val rho) (b x_val))

and act rho v =
  if Env.is_empty rho then v else
  let s = get_support v in
  if not (IdentSet.exists (fun i -> Env.mem i rho) s) then v else
  let needs_filter = Env.exists (fun i v -> not (IdentSet.mem i s) || (match v with Var (j, VI) -> i = j | _ -> false)) rho in
  let rho = if needs_filter then Env.filter (fun i v -> IdentSet.mem i s && (match v with Var (j, VI) -> i <> j | _ -> true)) rho else rho in
  if Env.is_empty rho then v else
  let h0 = (((val_hash v) * 65599) lxor (Env.fold (fun k v acc -> acc lxor (ident_hash k * 31) lxor val_hash v) rho 0)) land (act_cache_size - 2) in
  let h1 = h0 lor 1 in
  let (rho0, v0, r0) = act_cache.(h0) in
  if v == v0 && (rho == rho0 || Env.equal (==) rho rho0) then r0 else
  let (rho1, v1, r1) = act_cache.(h1) in
  if v == v1 && (rho == rho1 || Env.equal (==) rho rho1) then r1 else
  let r = act_internal rho v in
  act_cache.(h1) <- act_cache.(h0);
  act_cache.(h0) <- (rho, v, r);
  r

and act_internal rho v = match v with
  | VLam (t, ((x, b) as c)) as v' ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else VLam (t', c')
  | VPair (r, u, v')     ->
    let u' = act rho u in let v'' = act rho v' in
    if u == u' && v' == v'' then v else VPair (r, u', v'')
  | VLazySnd (_, r, u, v', s2) ->
    let u' = act rho u in
    let d = !ivar_depth in
    mk_lazy_snd r u'
      (lazy (at_depth d (fun () -> act rho (Lazy.force v'))))
      (lazy (act_support rho (Lazy.force s2)))
  | VKan u               -> VKan u
  | VPi (t, ((x, b) as c)) as v' ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else VPi (t', c')
  | VSig (t, ((x, b) as c)) as v' ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else VSig (t', c')
  | VPre u               -> VPre u
  | VPLam f              -> VPLam (act rho f)
  | Var (i, VI)          -> actVar rho i
  | Var (x, t) as v'     ->
    let t' = act rho t in
    begin match t' with
    | VSub (_, phi, u) when orEq phi vone -> app (u, VRef vone)
    | _ -> if t == t' then v' else Var (x, t')
    end
  | VApp (f, x) as v'    ->
    let f' = act rho f in let x' = act rho x in
    if f == f' && x == x' then v' else app (f', x')
  | VFst k as v'         -> let k' = act rho k in if k == k' then v' else vfst k'
  | VSnd k as v'         -> let k' = act rho k in if k == k' then v' else vsnd k'
  | VHole                -> VHole
  | VPathP v' as v''     -> let v''' = act rho v' in if v' == v''' then v'' else VPathP v'''
  | VPartialP (t, r) as v' ->
    let t' = act rho t in let r' = act rho r in
    if t == t' && r == r' then v' else VPartialP (t', r')
  | VSystem ts           ->
    VSystem (bimap (actVar rho) (fun nu (_, supp, lz) ->
      mk_face (act_support rho (drop_face nu supp)) (lazy (act rho (upd nu (Lazy.force lz))))) ts)
  | VSub (t, i, u) as v'  ->
    let t' = act rho t in let i' = act rho i in let u' = act rho u in
    if t == t' && i == i' && u == u' then v' else VSub (t', i', u')
  | VTransp (p, i) as v' ->
    let p' = act rho p in let i' = act rho i in
    if p == p' && i == i' then v' else VTransp (p', i')
  | VHComp (t, r, u, u0) as v ->
    let t' = act rho t in let r' = act rho r in
    let u' = act rho u in let u0' = act rho u0 in
    if t == t' && r == r' && u == u' && u0 == u0' then v
    else hcomp t' r' u' u0'
  | VAppFormula (f, x) as v ->
    let f' = act rho f in let x' = act rho x in
    if f == f' && x == x' then v else appFormula f' x'
  | VId v as v'          ->
    let v'' = act rho v in if v == v'' then v' else VId v''
  | VRef v as v'         ->
    let v'' = act rho v in if v == v'' then v' else VRef v''
  | VJ v as v'           ->
    let v'' = act rho v in if v == v'' then v' else VJ v''
  | VI                   -> VI
  | VDir d               -> VDir d
  | VAnd (u, v) as w     ->
    let u' = act rho u in let v' = act rho v in
    if u == u' && v == v' then w else andFormula (u', v')
  | VOr (u, v) as w      ->
    let u' = act rho u in let v' = act rho v in
    if u == u' && v == v' then w else orFormula (u', v')
  | VNeg u as v          ->
    let u' = act rho u in if u == u' then v else negFormula u'
  | VInc (t, r) as v     ->
    let t' = act rho t in let r' = act rho r in
    if t == t' && r == r' then v else VInc (t', r')
  | VOuc v as v'         ->
    let v'' = act rho v in if v == v'' then v' else ouc v''
  | VGlue v as v'        ->
    let v'' = act rho v in if v == v'' then v' else VGlue v''
  | VGlueElem (r, u, a) as v ->
    let r' = act rho r in let u' = act rho u in let a' = act rho a in
    if r == r' && u == u' && a == a' then v else glue r' u' a'
  | VUnglue (r, u, b) as v ->
    let r' = act rho r in let u' = act rho u in let b' = act rho b in
    if r == r' && u == u' && b == b' then v else unglue r' u' b'
  | VEmpty               -> VEmpty
  | VIndEmpty v' as v''  -> let v''' = act rho v' in if v' == v''' then v'' else VIndEmpty v'''
  | VUnit                -> VUnit
  | VStar                -> VStar
  | VIndUnit v' as v''   -> let v''' = act rho v' in if v' == v''' then v'' else VIndUnit v'''
  | VBool                -> VBool
  | VFalse               -> VFalse
  | VTrue                -> VTrue
  | VIndBool v' as v''   -> let v''' = act rho v' in if v' == v''' then v'' else VIndBool v'''
  | VNat                 -> VNat
  | VZero                -> VZero
  | VSucc v' as v''      -> let v''' = act rho v' in if v' == v''' then v'' else VSucc v'''
  | VPred v' as v''      ->
    let v''' = act rho v' in
    begin match v''' with
    | VSucc n -> n
    | VHComp (VNat, _, _, VSucc n) when !ivar_depth = 0 -> n
    | _ -> if v' == v''' then v'' else VPred v'''
    end
  | VIndNat (c, z, s) as v' ->
    let c' = act rho c in let z' = act rho z in let s' = act rho s in
    if c == c' && z == z' && s == s' then v' else VIndNat (c', z', s')
  | W (t, ((x, b) as c)) as v'  ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else W (t', c')
  | VSup (a, b) as v'    ->
    let a' = act rho a in let b' = act rho b in
    if a == a' && b == b' then v' else VSup (a', b')
  | VIndW (a, b, c) as v' ->
    let a' = act rho a in let b' = act rho b in let c' = act rho c in
    if a == a' && b == b' && c == c' then v' else VIndW (a', b', c')
  | VIm t as v'          -> let t' = act rho t in if t == t' then v' else VIm t'
  | VInf v' as v''       -> let v''' = act rho v' in if v' == v''' then v'' else inf v'''
  | VJoin v' as v''      -> let v''' = act rho v' in if v' == v''' then v'' else join v'''
  | VIndIm (a, b) as v'  ->
    let a' = act rho a in let b' = act rho b in
    if a == a' && b == b' then v' else VIndIm (a', b')
  | VCoequ (a, b, f, g) as v' ->
    let a' = act rho a in let b' = act rho b in let f' = act rho f in let g' = act rho g in
    if a == a' && b == b' && f == f' && g == g' then v' else VCoequ (a', b', f', g')
  | VIota2 (a, b, f, g, c) as v' ->
    let a' = act rho a in let b' = act rho b in let f' = act rho f in let g' = act rho g in let c' = act rho c in
    if a == a' && b == b' && f == f' && g == g' && c == c' then v' else VIota2 (a', b', f', g', c')
  | VResp (a, b, f, g, c) as v' ->
    let a' = act rho a in let b' = act rho b in let f' = act rho f in let g' = act rho g in let c' = act rho c in
    if a == a' && b == b' && f == f' && g == g' && c == c' then v' else VResp (a', b', f', g', c')
  | VIndCoequ (a, b, f, g, x, i, p) as v' ->
    let a' = act rho a in let b' = act rho b in let f' = act rho f in let g' = act rho g in let x' = act rho x in let i' = act rho i in let p' = act rho p in
    if a == a' && b == b' && f == f' && g == g' && x == x' && i == i' && p == p' then v' else VIndCoequ (a', b', f', g', x', i', p')
  | VDisc (s, a) as v' ->
    let s' = act rho s in let a' = act rho a in
    if s == s' && a == a' then v' else VDisc (s', a')
  | VBase (s, a, x) as v' ->
    let s' = act rho s in let a' = act rho a in let x' = act rho x in
    if s == s' && a == a' && x == x' then v' else VBase (s', a', x')
  | VHub (s, a, f) as v' ->
    let s' = act rho s in let a' = act rho a in let f' = act rho f in
    if s == s' && a == a' && f == f' then v' else VHub (s', a', f')
  | VSpoke (s, a, f, x) as v' ->
    let s' = act rho s in let a' = act rho a in let f' = act rho f in let x' = act rho x in
    if s == s' && a == a' && f == f' && x == x' then v' else VSpoke (s', a', f', x')
  | VIndDisc (s, a, x, nc, nh, ns) as v ->
    let s' = act rho s in let a' = act rho a in let x' = act rho x in let nc' = act rho nc in let nh' = act rho nh in let ns' = act rho ns in
    if s == s' && a == a' && x == x' && nc == nc' && nh == nh' && ns == ns' then v else VIndDisc (s', a', x', nc', nh', ns')
  | VFla t as v          ->
    let t' = act rho t in if t == t' then v else VFla t'
  | VFlaUnit v as v'     ->
    let v'' = act rho v in if v == v'' then v' else flaunit v''
  | VFlaCounit v as v'   ->
    let v'' = act rho v in if v == v'' then v' else flacounit v''
  | VIndFla (a, b) as v  ->
    let a' = act rho a in let b' = act rho b in
    if a == a' && b == b' then v else VIndFla (a', b')
  | VModalPi (mu, t, ((x, b) as c)) as v' ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else VModalPi (mu, t', c')
  | VModalLam (mu, t, ((x, b) as c)) as v' ->
    let t' = act rho t in
    let s_b = IdentSet.remove x (get_support v') in
    let c' = if IdentSet.exists (fun i -> Env.mem i rho) s_b
             then mk_acted_clos t x rho b
             else c in
    if t == t' && c == c' then v' else VModalLam (mu, t', c')
  | VOp t as v ->
    let t' = act rho t in if t == t' then v else op_type t'
  | VOpIntro v as v' ->
    let v'' = act rho v in if v == v'' then v' else op_intro v''
  | VOpElim v as v' ->
    let v'' = act rho v in if v == v'' then v' else op_elim v''
  | VD1 -> VD1
  | VDDir _ as v -> v
  | VDAnd (a, b) as v ->
    let a' = act rho a in let b' = act rho b in
    if a == a' && b == b' then v else andDFormula (a', b')
  | VDOr (a, b) as v ->
    let a' = act rho a in let b' = act rho b in
    if a == a' && b == b' then v else orDFormula (a', b')
  | VExt t as v ->
    let t' = act rho t in if t == t' then v else VExt t'
  | VDLam t as v ->
    let t' = act rho t in if t == t' then v else VDLam t'
  | VDApp (f, x) as v ->
    let f' = act rho f in let x' = act rho x in
    if f == f' && x == x' then v else dapp f' x'

and act_system rho ts =
  let ts' = bimap (actVar rho) (fun mu -> upd mu >> act rho) ts in
  if ts == ts' then ts else ts'

and actVar rho i = match Env.find_opt i rho with
  | Some v -> v
  | None   -> Var (i, VI)

and act0 i j = act (Env.add i j Env.empty)

and conv v1 v2 = traceConv v1 v2;
  if v1 == v2 then true else
  let h0 = ((val_hash v1) lxor (val_hash v2)) land (conv_cache_size - 2) in
  let h1 = h0 lor 1 in
  let (a0, b0, r0) = conv_cache.(h0) in
  if (v1 == a0 && v2 == b0) || (v1 == b0 && v2 == a0) then (incr conv_hits; r0) else
  let (a1, b1, r1) = conv_cache.(h1) in
  if (v1 == a1 && v2 == b1) || (v1 == b1 && v2 == a1) then (incr conv_hits; r1) else
  (incr conv_misses;
  let r = conv_internal v1 v2 in
  conv_cache.(h1) <- conv_cache.(h0);
  conv_cache.(h0) <- (v1, v2, r);
  r)

and conv_internal v1 v2 =
  burn ();
  if convWithSystem (v1, v2) then true else
  let res =
    match v1, v2 with
    | (VPair _ | VLazySnd _), (VPair _ | VLazySnd _) ->
      conv (vfst v1) (vfst v2) && conv (vsnd v1) (vsnd v2)
    | (VPair _ | VLazySnd _), v ->
      conv (vfst v1) (vfst v) && conv (vsnd v1) (vsnd v)
    | v, (VPair _ | VLazySnd _) ->
      conv (vfst v) (vfst v2) && conv (vsnd v) (vsnd v2)
    | VKan u, VKan v -> ieq u v
    | VPi  (a, (_, f)), VPi  (b, (_, g))
    | VSig (a, (_, f)), VSig (b, (_, g))
    | W    (a, (_, f)), W    (b, (_, g)) ->
      conv a b && (f == g || (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
        let run () = conv (f x) (g x) in
        let r = match a with VI -> at_depth (!ivar_depth + 1) run | _ -> run () in
        decr conv_depth; r))
    | VLam (a, (_, f)), VLam (b, (_, g)) ->
      conv a b && (f == g || conv a VEmpty || (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
        let run () = conv (f x) (g x) in
        let r = match a with VI -> at_depth (!ivar_depth + 1) run | _ -> run () in
        decr conv_depth; r))
    | VLam (a, (_, f)), b | b, VLam (a, (_, f)) ->
      (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
       let run () = conv (app (b, x)) (f x) in
       let r = match a with VI -> at_depth (!ivar_depth + 1) run | _ -> run () in
       decr conv_depth; r)
    | VModalPi (m1, a, (_, f)), VModalPi (m2, b, (_, g)) ->
      m1 = m2 && conv a b && (f == g || (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
        let r = conv (f x) (g x) in decr conv_depth; r))
    | VModalLam (m1, a, (_, f)), VModalLam (m2, b, (_, g)) ->
      m1 = m2 && conv a b && (f == g || conv a VEmpty || (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
        let r = conv (f x) (g x) in decr conv_depth; r))
    | VModalLam (_, a, (_, f)), b | b, VModalLam (_, a, (_, f)) ->
      (incr conv_depth; let x = Var (Ident ("__conv__", Int64.of_int !conv_depth), a) in
       let r = conv (app (b, x)) (f x) in decr conv_depth; r)
    | VDLam f, VDLam g ->
      (incr conv_depth; let t = Var (Ident ("__conv_ddim__", Int64.of_int !conv_depth), VD1) in
       let r = conv (app (f, t)) (app (g, t)) in decr conv_depth; r)
    | VDLam f, v | v, VDLam f ->
      (incr conv_depth; let t = Var (Ident ("__conv_ddim__", Int64.of_int !conv_depth), VD1) in
       let r = conv (dapp v t) (app (f, t)) in decr conv_depth; r)
    | VPre u, VPre v -> ieq u v
    | VPLam f, VPLam g -> (incr conv_depth; let i = Var (Ident ("__conv_dim__", Int64.of_int !conv_depth), VI) in
       let r = at_depth (!ivar_depth + 1) (fun () -> conv (app (f, i)) (app (g, i))) in decr conv_depth; r)
    | VPLam f, v | v, VPLam f -> (incr conv_depth; let i = Var (Ident ("__conv_dim__", Int64.of_int !conv_depth), VI) in
       let r = at_depth (!ivar_depth + 1) (fun () -> conv (appFormula v i) (app (f, i))) in decr conv_depth; r)
    | Var (u, _), Var (v, _) -> u = v
    | VApp (f, a), VApp (g, b) -> (f == g || conv f g) && (a == b || conv a b)
    | VFst x, VFst y | VSnd x, VSnd y -> x == y || conv x y
    | VPathP v, VPathP u -> v == u || conv v u
    | VPartialP (t1, r1), VPartialP (t2, r2) -> (t1 == t2 || conv t1 t2) && (r1 == r2 || conv r1 r2)
    | VAppFormula (f, x), VAppFormula (g, y) -> (f == g || conv f g) && (x == y || conv x y)
    | VSystem xs, VSystem ys ->
      xs == ys || (System.cardinal xs = System.cardinal ys &&
      System.for_all (fun alpha f1 ->
        match System.find_opt alpha ys with
        | Some f2 -> conv (upd alpha (force_face f1)) (upd alpha (force_face f2))
        | None -> false) xs)
    | VSystem xs, x | x, VSystem xs ->
      if System.is_empty xs then
        (try match inferV x with VPartialP (_, r) -> orEq r vzero | _ -> false with Failure _ as e -> raise e | _ -> false)
      else System.for_all (fun alpha f -> conv (app (upd alpha x, VRef vone)) (force_face f)) xs
    | VTransp (p, i), VTransp (q, j) -> (p == q || conv p q) && (i == j || conv i j)
    | VHComp (t1, r1, u1, v1), VHComp (t2, r2, u2, v2) -> (t1 == t2 || conv t1 t2) && (r1 == r2 || conv r1 r2) && (u1 == u2 || conv u1 u2) && (v1 == v2 || conv v1 v2)
    | VSub (a, i, u), VSub (b, j, v) -> (a == b || conv a b) && (i == j || conv i j) && (u == v || conv u v)
    | VOr _, _ | _, VOr _
    | VAnd _, _ | _, VAnd _
    | VNeg _, _ | _, VNeg _
    | VDir _, _ | _, VDir _ -> orEq v1 v2
    | VI, VI -> true
    | VId u, VId v | VJ u, VJ v -> u == v || conv u v
    | VInc (t1, r1), VInc (t2, r2) -> (t1 == t2 || conv t1 t2) && (r1 == r2 || conv r1 r2)
    | VOuc u, VOuc v -> u == v || conv u v
    | VGlue v, VGlue u -> u == v || conv u v
    | VGlueElem (r1, u1, a1), VGlueElem (r2, u2, a2) -> (r1 == r2 || r1 = r2) && (u1 == u2 || conv u1 u2) && (a1 == a2 || conv a1 a2)
    | VUnglue (r1, u1, a1), VUnglue (r2, u2, a2) -> (r1 == r2 || r1 = r2) && (u1 == u2 || conv u1 u2) && (a1 == a2 || conv a1 a2)
    | VEmpty, VEmpty -> true
    | VIndEmpty u, VIndEmpty v -> conv u v
    | VUnit, VUnit -> true
    | VStar, VStar -> true
    | VIndUnit u, VIndUnit v -> conv u v
    | VBool, VBool -> true
    | VFalse, VFalse -> true
    | VTrue, VTrue -> true
    | VIndBool u, VIndBool v -> conv u v
    | VNat, VNat | VZero, VZero -> true
    | VSucc u, VSucc v -> conv u v
    | VPred (VSucc u), v | v, VPred (VSucc u) -> conv u v
    | VPred (VHComp (VNat, _, _, VSucc u)), v when !ivar_depth = 0 -> conv u v
    | v, VPred (VHComp (VNat, _, _, VSucc u)) when !ivar_depth = 0 -> conv u v
    | VPred u, VPred v -> conv u v
    | VIndNat (c1, z1, s1), VIndNat (c2, z2, s2) -> conv c1 c2 && conv z1 z2 && conv s1 s2
    | VSup (a1, b1), VSup (a2, b2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2)
    | VIndW (a1, b1, c1), VIndW (a2, b2, c2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2) && (c1 == c2 || conv c1 c2)
    | VIm u, VIm v -> u == v || conv u v
    | VInf u, VInf v -> u == v || conv u v
    | VJoin u, VJoin v -> u == v || conv u v
    | VIndIm (a1, b1), VIndIm (a2, b2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2)
    | VFla u, VFla v -> u == v || conv u v
    | VFlaUnit u, VFlaUnit v -> u == v || conv u v
    | VFlaCounit u, VFlaCounit v -> u == v || conv u v
    | VIndFla (a1, b1), VIndFla (a2, b2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2)
    | VOp u, VOp v -> u == v || conv u v
    | VOpIntro u, VOpIntro v -> u == v || conv u v
    | VOpElim u, VOpElim v -> u == v || conv u v
    | VD1, VD1 -> true
    | VDOr _, _ | _, VDOr _
    | VDAnd _, _ | _, VDAnd _
    | VDDir _, _ | _, VDDir _ -> dOrEq v1 v2
    | VExt u, VExt v -> u == v || conv u v
    | VDApp (f, x), VDApp (g, y) -> (f == g || conv f g) && (x == y || conv x y)
    | VCoequ (a1, b1, f1, g1), VCoequ (a2, b2, f2, g2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2) && (f1 == f2 || conv f1 f2) && (g1 == g2 || conv g1 g2)
    | VIota2 (a1, b1, f1, g1, c1), VIota2 (a2, b2, f2, g2, c2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2) && (f1 == f2 || conv f1 f2) && (g1 == g2 || conv g1 g2) && (c1 == c2 || conv c1 c2)
    | VResp (a1, b1, f1, g1, c1), VResp (a2, b2, f2, g2, c2) -> (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2) && (f1 == f2 || conv f1 f2) && (g1 == g2 || conv g1 g2) && (c1 == c2 || conv c1 c2)
    | VIndCoequ (a1, b1, f1, g1, x1, i1, p1), VIndCoequ (a2, b2, f2, g2, x2, i2, p2) ->
      (a1 == a2 || conv a1 a2) && (b1 == b2 || conv b1 b2) && (f1 == f2 || conv f1 f2) && (g1 == g2 || conv g1 g2) && (x1 == x2 || conv x1 x2) && (i1 == i2 || conv i1 i2) && (p1 == p2 || conv p1 p2)
    | VDisc (s1, a1), VDisc (s2, a2) -> (s1 == s2 || conv s1 s2) && (a1 == a2 || conv a1 a2)
    | VBase (s1, a1, x1), VBase (s2, a2, x2) -> (s1 == s2 || conv s1 s2) && (a1 == a2 || conv a1 a2) && (x1 == x2 || conv x1 x2)
    | VHub (s1, a1, f1), VHub (s2, a2, f2) -> (s1 == s2 || conv s1 s2) && (a1 == a2 || conv a1 a2) && (f1 == f2 || conv f1 f2)
    | VSpoke (s1, a1, f1, x1), VSpoke (s2, a2, f2, x2) -> (s1 == s2 || conv s1 s2) && (a1 == a2 || conv a1 a2) && (f1 == f2 || conv f1 f2) && (x1 == x2 || conv x1 x2)
    | VIndDisc (s1, a1, x1, nc1, nh1, ns1), VIndDisc (s2, a2, x2, nc2, nh2, ns2) ->
      (s1 == s2 || conv s1 s2) && (a1 == a2 || conv a1 a2) && (x1 == x2 || conv x1 x2) && (nc1 == nc2 || conv nc1 nc2) && (nh1 == nh2 || conv nh1 nh2) && (ns1 == ns2 || conv ns1 ns2)
    | VGlueElem (r, u, a), v | v, VGlueElem (r, u, a) -> conv a (unglue r u v)
    | _, _ -> false
  in
  if res then true else
  let is_deferred_path = function
    | VApp (VTransp (VPLam (VLam (VI, (_, g))), _), _) ->
      let i' = freshName "ι" in
      (match g (Var (i', VI)) with VApp (VApp (VPathP _, _), _) -> true | _ -> false)
    | VHComp (VApp (VApp (VPathP _, _), _), _, _, _) -> true
    | _ -> false
  in
  if is_deferred_path v1 || is_deferred_path v2 then
    (incr conv_depth;
     let d = Var (Ident ("__conv_dim__", Int64.of_int !conv_depth), VI) in
     let r = at_depth (!ivar_depth + 1) (fun () -> conv (appFormula v1 d) (appFormula v2 d)) in
     decr conv_depth; r)
  else convProofIrrel v1 v2

and convWithSystem = function
  | v, VApp (VSystem ts, _) | VApp (VSystem ts, _), v ->
    not (System.is_empty ts) && System.for_all (fun mu f -> conv (upd mu v) (force_face f)) ts
  | _, _ -> false

and convProofIrrel v1 v2 =
  match v1, v2 with
  | (VPair _ | VLazySnd _ | VPLam _ | VHole | VLam _ | VPi _ | VSig _ | W _ | VKan _ | VPre _ | VSystem _), _
  | _, (VPair _ | VLazySnd _ | VPLam _ | VHole | VLam _ | VPi _ | VSig _ | W _ | VKan _ | VPre _ | VSystem _) -> false
  | _ ->
  try match inferV v1, inferV v2 with
    (* Id A a b is proof-irrelevant *)
    | VApp (VApp (VId t1, a1), b1), VApp (VApp (VId t2, a2), b2) -> conv t1 t2 && conv a1 a2 && conv b1 b2
    | VEmpty, VEmpty -> !Options.irrelevance
    | VUnit, VUnit -> !Options.irrelevance
    | _, _ -> false
  with Failure _ as e -> raise e | _ -> false

and eqNf v1 v2 : unit = traceEqNF v1 v2;
  if conv v1 v2 then () else raise (Internal (Ineq (rbV v1, rbV v2)))

(* Type checker itself *)

and lookup ctx x = match ctx_find_opt x ctx with
  | Some (sc, _, Value v, _) ->
    if sc = Local && ctx.locks <> [] && v <> VI then begin
      let d0 = Option.value ~default:0 (Env.find_opt x ctx.lock_depth) in
      let applied = take_n (List.length ctx.locks - d0) ctx.locks in
      let mu_lock = mode_comp_list applied in
      if v = VD1 then begin
        if mu_lock = MFlat then raise (Internal (ModalLockViolation (x, MId, MFlat)))
      end else begin
        let nu = Option.value ~default:MId (Env.find_opt x ctx.modes) in
        if not (mode_leq nu mu_lock) then raise (Internal (ModalLockViolation (x, nu, mu_lock)))
      end
    end else if sc = Local && ctx.locks = [] && v <> VI && v <> VD1 then begin
      let nu = Option.value ~default:MId (Env.find_opt x ctx.modes) in
      if not (mode_leq nu MId) then raise (Internal (ModalLockViolation (x, nu, MId)))
    end;
    v
  | Some (_, _, Lazy (g, e, r), _) ->
    begin match !r with
    | Some v -> v
    | None ->
      let v = eval { empty_ctx with globals = g } e in
      mark_closed v;
      r := Some v;
      v
    end
  | Some (_, _, Exp e, _)   -> eval ctx e
  | None                    -> raise (Internal (VariableNotFound x))

and check ctx (e0 : exp) (t0 : value) = traceCheck e0 t0;
  try match e0, t0 with
  | ELam (a, (p, b)), VPi (t, (_, g)) ->
    ignore (extSet (infer ctx a)); eqNf (eval ctx a) t;
    let x = Var (p, t) in let ctx' = upLocal ctx p t x in
    let run () = check ctx' b (g x) in
    begin match t with VI -> at_depth (!ivar_depth + 1) run | _ -> run () end
  | EModalLam (mu, a, (p, b)), VModalPi (mu', t, (_, g)) ->
    if mu <> mu' then raise (Internal (Ineq (rbV (VModalPi (mu, eval ctx a, (p, fun _ -> VHole))), rbV t0)));
    ignore (extSet (infer ctx a)); eqNf (eval ctx a) t;
    let x = Var (p, t) in let ctx' = upLocalMode ctx mu p t x in
    check ctx' b (g x)
  | EDLam (ELam (ED1, (i, e))), VApp (VApp (VExt p, u0), u1) ->
    let v = Var (i, VD1) in let ctx' = upLocal ctx i VD1 v in
    let v0 = eval (upLocal ctx i VD1 vzero_d) e in
    let v1 = eval (upLocal ctx i VD1 vone_d) e in
    check ctx' e (dapp p v);
    eqNf v0 u0; eqNf v1 u1
  | EPair (r, e1, e2), VSig (t, (p, g)) ->
    ignore (extSet (inferV t)); check ctx e1 t;
    check ctx e2 (g (eval ctx e1));
    begin match p with
      | Ident (v, _) -> r := Some v
      | Irrefutable -> ()
    end
  | EHole, v -> traceHole v ctx; raise (Internal (InferError EHole))
  | EPLam (ELam (EI, (i, e))), VApp (VApp (VPathP p, u0), u1) ->
    let v = Var (i, VI) in let ctx' = upLocal ctx i VI v in
    let v0 = eval (upLocal ctx i VI vzero) e in
    let v1 = eval (upLocal ctx i VI vone) e in
    at_depth (!ivar_depth + 1) (fun () -> check ctx' e (appFormula p v));
    eqNf v0 u0; eqNf v1 u1

  | e, VPre u -> begin

    match infer ctx e with
    | VKan v | VPre v -> if ieq u v then () else raise (Internal (Ineq (EPre u, EPre v)))
    | t -> raise (Internal (Ineq (EPre u, rbV t)))
  end
  | ESystem ts, VPartialP (u, i) ->
    eqNf (getFormulaV ts) i;
    System.iter (fun alpha e ->
      check (faceEnv alpha ctx) e
        (app (upd alpha u, VRef vone))) ts;
    checkOverlapping ctx ts
  | e, VSub (t, phi, u) ->
    check ctx e t;
    List.iter (fun mu -> eqNf (eval (faceEnv mu ctx) e) (app (upd mu u, VRef vone))) (solve phi One)
  | e, t ->
    let t' = infer ctx e in
    if conv t t' then () else
    match t' with
    | VSub (t_base, _, _) when conv t t_base -> ()
    | _ -> eqNf t' t
  with exc -> let (err, es) = extTraceback (extErr exc) in raise (Internal (Traceback (err, (e0, rbV t0) :: es)))

and checkOverlapping ctx ts =
  System.iter (fun alpha e1 ->
    System.iter (fun beta e2 ->
      if not (Env.equal (=) alpha beta) && comparable alpha beta then
        let ctx' = faceEnv (meet alpha beta) ctx in
        eqNf (eval ctx' e1) (eval ctx' e2)
      else ()) ts) ts

and infer ctx e : value = traceInfer e; match e with
  | EVar x -> lookup ctx x
  | EKan u -> VKan (Z.succ u)
  | EPi (a, (p, b)) -> inferTele ctx (if !Options.impredicativity then impred else imax) p a b
  | ESig (a, (p, b)) | EW (a, (p, b)) -> inferTele ctx imax p a b
  | ELam (a, (p, b)) -> inferLam ctx p a b
  | EPLam (ELam (EI, (i, e))) ->
    let ctx' = upLocal ctx i VI (Var (i, VI)) in
    let captured = !ivar_depth in
    ignore (at_depth (captured + 1) (fun () -> infer ctx' e));
    let g j =
      let d = match j with Var (_, VI) -> captured + 1 | _ -> captured in
      at_depth d (fun () -> eval (upLocal ctx i VI j) e) in
    let t = VLam (VI, (freshName "ι", fun x ->
      let d = match x with Var (_, VI) -> captured + 1 | _ -> captured in
      at_depth d (fun () -> inferV (g x)))) in
    VApp (VApp (VPathP (VPLam t), g vzero), g vone)
  | EApp (f, x) -> begin match infer ctx f with
    | VPartialP (t, i) -> check ctx x (isOne i); app (t, eval ctx x)
    | VPi (t, (_, g)) -> check ctx x t; g (eval ctx x)
    | VModalPi (mu, t, (_, g)) ->
      let ctx_l = lock_ctx mu ctx in
      check ctx_l x t; g (eval ctx_l x)
    | v -> raise (Internal (ExpectedPi (rbV v)))
  end
  | EModalPi (mu, a, (p, b)) ->
    inferModalTele ctx mu (if !Options.impredicativity then impred else imax) p a b
  | EModalLam (mu, a, (p, b)) -> inferModalLam ctx mu p a b
  | EModalApp (mu, f, x) -> begin match infer ctx f with
    | VModalPi (mu', t, (_, g)) when mu = mu' ->
      let ctx_l = lock_ctx mu ctx in
      check ctx_l x t; g (eval ctx_l x)
    | v -> raise (Internal (ExpectedModalPi (rbV v)))
  end
  | EOp e -> let t = infer ctx e in ignore (extSet t); t
  | EOpIntro e -> op_type (infer (lock_ctx MOp ctx) e)
  | EOpElim e -> extOp (infer (lock_ctx MOp ctx) e)
  | ED1 -> VPre Z.zero | EDDir _ -> VD1
  | EDOr (e1, e2) | EDAnd (e1, e2) -> check ctx e1 VD1; check ctx e2 VD1; VD1
  | EExt p -> inferExt ctx p
  | EDLam (ELam (ED1, (i, e))) ->
    let ctx' = upLocal ctx i VD1 (Var (i, VD1)) in
    ignore (infer ctx' e);
    let g j = eval (upLocal ctx i VD1 j) e in
    let t = VLam (VD1, (freshName "τ", fun x -> inferV (g x))) in
    VApp (VApp (VExt (VDLam t), g vzero_d), g vone_d)
  | EDLam _ -> raise (Internal (InferError e))
  | EDApp (f, x) -> check ctx x VD1;
    let (p, _, _) = extExt (infer ctx f) in
    dapp p (eval ctx x)
  | EFst e -> fst (extSigG (infer ctx e))
  | ESnd e -> let (_, (_, g)) = extSigG (infer ctx e) in g (vfst (eval ctx e))
  | EField (e, p) -> inferField ctx p e
  | EPre u -> VPre (Z.succ u)
  | EPathP p -> inferPath ctx p
  | EPartial e -> let n = extSet (infer ctx e) in implv VI (VPre n)
  | EPartialP (u, r0) -> check ctx r0 VI; let t = infer ctx u in
  begin match t with
    | VPartialP (ts, r) -> eqNf r (eval ctx r0); inferV (inferV ts)
    | _ -> failwith "Expected partial function into universe"
  end
  | EAppFormula (f, x) -> check ctx x VI;
    let (p, _, _) = extPathP (infer ctx f) in
    appFormula p (eval ctx x)

  | ETransp (p, i) -> inferTransport ctx p i
  | EHComp (e, i, u, u0) -> let t = eval ctx e in let r = eval ctx i in
    ignore (extKan (infer ctx e)); check ctx i VI;
    check ctx u (implv VI (partialv t r)); check ctx u0 t;
    List.iter (fun phi -> let ctx' = faceEnv phi ctx in
      eqNf (eval ctx' (hcompval u)) (eval ctx' u0)) (solve r One); t
  | ESub (a, i, u) -> let n = extSet (infer ctx a) in check ctx i VI;
    check ctx u (partialv (eval ctx a) (eval ctx i)); VPre n
  | EI -> VPre Z.zero | EDir _ -> VI
  | ENeg e -> check ctx e VI; VI
  | EOr (e1, e2) | EAnd (e1, e2) -> check ctx e1 VI; check ctx e2 VI; VI
  | EId e -> let v = eval ctx e in let n = extSet (infer ctx e) in implv v (implv v (VPre n))
  | ERef e -> let v = eval ctx e in let t = infer ctx e in VApp (VApp (VId t, v), v)
  | EJ e -> inferJ (eval ctx e) (infer ctx e)
  | EInc (e, r) -> ignore (extKan (infer ctx e)); check ctx r VI; inferInc (eval ctx e) (eval ctx r)
  | EOuc e -> begin match infer ctx e with
    | VSub (t, _, _) -> t
    | _ -> raise (Internal (ExpectedSubtype e))
  end
  | ESystem ts -> checkOverlapping ctx ts;
    VPartialP (VSystem (System.mapi (fun mu e -> strict_face (infer (faceEnv mu ctx) e)) ts),
               getFormulaV ts)
  | EGlue e -> ignore (extKan (infer ctx e)); inferGlue (eval ctx e)
  | EGlueElem (e, u0, a) -> check ctx e VI; let r = eval ctx e in let t = infer ctx a in
    check ctx u0 (partialv (equivPtSingl t) r); let u = eval ctx u0 in
    (* Γ, φ ⊢ a ≡ f t where u = [φ ↦ (T, (f, e), t)] *)
    List.iter (fun mu -> let v = app (upd mu u, VRef vone) in let f = vfst (vfst (vsnd v)) in
      eqNf (eval (faceEnv mu ctx) a) (app (f, vsnd (vsnd v)))) (solve r One);
    inferGlueElem r u t
  | EUnglue (r, u, e) -> let (t, r', u') = extGlue (infer ctx e) in
    eqNf (eval ctx r) r'; eqNf (eval ctx u) u'; t
  | EEmpty | EUnit | EBool | ENat -> VKan Z.zero
  | EStar -> VUnit | EFalse | ETrue -> VBool | EZero -> VNat
  | ESucc e -> check ctx e VNat; VNat
  | EIndEmpty e -> ignore (extSet (infer ctx e)); implv VEmpty (eval ctx e)
  | EIndUnit e -> inferInd false ctx VUnit e recUnit
  | EIndBool e -> inferInd false ctx VBool e recBool
  | EIndNat (c, z, s) ->
    let tc = eval ctx c in
    let (t1, (_, g)) = extPiG (infer ctx c) in
    eqNf t1 VNat;
    ignore (extSet (g (Var (freshName "n", VNat))));
    ignore (check ctx z (app (tc, VZero)));
    ignore (check ctx s (VPi (VNat, (freshName "n", fun n -> implv (app (tc, n)) (app (tc, VSucc n))))));
    VPi (VNat, (freshName "n", fun n -> app (tc, n)))
  | ESup (a, b) -> let t = eval ctx a in ignore (extSet (infer ctx a));
    let (t', (p, g)) = extPiG (infer ctx b) in eqNf t t';
    ignore (extSet (g (Var (p, t))));
    inferSup t (eval ctx b)
  | EIndW (a, b, c) -> let t = eval ctx a in ignore (extSet (infer ctx a));
    let (t', (p, g)) = extPiG (infer ctx b) in
    eqNf t t'; ignore (extSet (g (Var (p, t))));

    let (w', (q, h)) = extPiG (infer ctx c) in
    eqNf (wtype t (eval ctx b)) w';
    ignore (extSet (h (Var (q, w'))));

    inferIndW t (eval ctx b) (eval ctx c)
  | EIm e -> let t = infer ctx e in ignore (extSet t); t
  | EInf e -> VIm (infer ctx e)
  | EJoin e -> let t = extIm (infer ctx e) in ignore (extIm t); t
  | EIndIm (a, b) -> ignore (extSet (infer ctx a)); let t = eval ctx a in
    let (c, (x, g)) = extPiG (infer ctx b) in eqNf (VIm t) c;
    ignore (extSet (g (Var (x, c)))); inferIndIm t (eval ctx b)
  | EFla e -> let t = infer ctx e in ignore (extSet t); t
  | EFlaUnit e -> VFla (infer ctx e)
  | EFlaCounit e -> extFla (infer ctx e)
  | EIndFla (a, b) -> ignore (extSet (infer ctx a)); let t = eval ctx a in
    let (c, (x, g)) = extPiG (infer ctx b) in eqNf (VFla t) c;
    ignore (extSet (g (Var (x, c)))); inferIndFla t (eval ctx b)
  | ECoequ (a, b, f, g) ->
    let ta = eval ctx a in let na = extSet (infer ctx a) in
    let tb = eval ctx b in let nb = extSet (infer ctx b) in
    check ctx f (implv ta tb); check ctx g (implv ta tb);
    VKan (max na nb)
  | EIota2 (a, b, f, g, c) ->
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    let tb = eval ctx b in ignore (extSet (infer ctx b));
    check ctx f (implv ta tb); check ctx g (implv ta tb);
    check ctx c tb; VCoequ (ta, tb, eval ctx f, eval ctx g)
  | EResp (a, b, f, g, c) ->
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    let tb = eval ctx b in ignore (extSet (infer ctx b));
    check ctx f (implv ta tb); check ctx g (implv ta tb);
    check ctx c ta;
    let ef = eval ctx f in let eg = eval ctx g in
    let ec = eval ctx c in let t = VCoequ (ta, tb, ef, eg) in
    let p = VPLam (VLam (VI, (freshName "i", fun _ -> t))) in
    VApp (VApp (VPathP p, VIota2 (ta, tb, ef, eg, app (ef, ec))), VIota2 (ta, tb, ef, eg, app (eg, ec)))
  | EIndCoequ (a, b, f, g, x, i, rho) ->
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    let tb = eval ctx b in ignore (extSet (infer ctx b));
    check ctx f (implv ta tb); check ctx g (implv ta tb);
    let ef = eval ctx f in let eg = eval ctx g in
    let t = VCoequ (ta, tb, ef, eg) in
    let tx = eval ctx x in
    let (t1, (_, gx)) = extPiG (infer ctx x) in
    eqNf t1 t;
    ignore (extSet (gx (Var (freshName "z", t))));
    check ctx i (VPi (tb, (freshName "b", fun c -> app (tx, VIota2 (ta, tb, ef, eg, c)))));
    let ti = eval ctx i in
    check ctx rho (VPi (ta, (freshName "a", fun c ->
      let p = VPLam (VLam (VI, (freshName "k", fun k ->
        app (tx, appFormula (VResp (ta, tb, ef, eg, c)) k)))) in
      let u0 = app (ti, app (ef, c)) in let u1 = app (ti, app (eg, c)) in
      VApp (VApp (VPathP p, u0), u1))));
    VPi (t, (freshName "z", fun z -> app (tx, z)))
  | EDisc (s, a) ->
    ignore (eval ctx s); let ns = extSet (infer ctx s) in
    ignore (eval ctx a); let na = extSet (infer ctx a) in
    VKan (max ns na)
  | EBase (s, a, v) ->
    let ts = eval ctx s in ignore (extSet (infer ctx s));
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    check ctx v ta; VDisc (ts, ta)
  | EHub (s, a, f) ->
    let ts = eval ctx s in ignore (extSet (infer ctx s));
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    check ctx f (implv ts (VDisc (ts, ta))); VDisc (ts, ta)
  | ESpoke (s, a, f, y) ->
    let ts = eval ctx s in ignore (extSet (infer ctx s));
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    let ef = eval ctx f in let ey = eval ctx y in
    check ctx f (implv ts (VDisc (ts, ta)));
    check ctx y ts;
    let t = VDisc (ts, ta) in
    let p = VPLam (VLam (VI, (freshName "i", fun _ -> t))) in
    VApp (VApp (VPathP p, VHub (ts, ta, ef)), app (ef, ey))
  | EIndDisc (s, a, x, nc, nh, ns) ->
    let ts = eval ctx s in ignore (extSet (infer ctx s));
    let ta = eval ctx a in ignore (extSet (infer ctx a));
    let tx = eval ctx x in
    let td = VDisc (ts, ta) in
    (* Same universe rule as coequ-ind. A motive may land in U or U₁.
       The Brunerie code families are maps into SET and GROUPOID. *)
    let (t1, (_, gx)) = extPiG (infer ctx x) in
    eqNf t1 td;
    ignore (extSet (gx (Var (freshName "z", td))));
    check ctx nc (VPi (ta, (freshName "a", fun v -> app (tx, VBase (ts, ta, v)))));
    let _tnc = eval ctx nc in
    check ctx nh (VPi (implv ts (VDisc (ts, ta)), (freshName "f", fun f ->
      VPi (VPi (ts, (freshName "s", fun v -> app (tx, app (f, v)))), (freshName "nF", fun _ ->
        app (tx, VHub (ts, ta, f)))))));
    let tnh = eval ctx nh in
    check ctx ns (VPi (implv ts (VDisc (ts, ta)), (freshName "f", fun f ->
      VPi (VPi (ts, (freshName "s", fun v -> app (tx, app (f, v)))), (freshName "nF", fun nF ->
        VPi (ts, (freshName "y", fun y ->
          let p = VPLam (VLam (VI, (freshName "k", fun k ->
            app (tx, appFormula (VSpoke (ts, ta, f, y)) k)))) in
          let u0 = app (app (tnh, f), nF) in
          let u1 = app (nF, y) in
          VApp (VApp (VPathP p, u0), u1))))))));
    VPi (VDisc (ts, ta), (freshName "z", fun z -> app (tx, z)))
  | EPLam _ | EPair _ | EHole -> raise (Internal (InferError e))

and inferInd fibrant ctx t e f =
  let (t', (p, g)) = extPiG (infer ctx e) in eqNf t t'; let k = g (Var (p, t)) in
  ignore (if fibrant then extKan k else extSet k); f (eval ctx e)

and inferField ctx p e = snd (getField p (eval ctx e) (infer ctx e))

and inferTele ctx g p a b =
  let ta = infer ctx a in
  ignore (extSet ta);
  let t = eval ctx a in let x = Var (p, t) in
  let ctx' = upLocal ctx p t x in
  let run () = infer ctx' b in
  let v = match t with VI -> at_depth (!ivar_depth + 1) run | _ -> run () in
  g ta v

and inferLam ctx p a e =
  ignore (extSet (infer ctx a)); let t = eval ctx a in
  let captured = !ivar_depth in
  let run () = infer (upLocal ctx p t (Var (p, t))) e in
  ignore (match t with VI -> at_depth (captured + 1) run | _ -> run ());
  VPi (t, (p, fun x ->
    let d = match t, x with VI, Var (_, VI) -> captured + 1 | _ -> captured in
    at_depth d (fun () -> inferV (eval (upLocal ctx p t x) e))))

and inferModalTele ctx mu g p a b =
  let ta = infer ctx a in
  ignore (extSet ta);
  let t = eval ctx a in let x = Var (p, t) in
  let ctx' = upLocalMode ctx mu p t x in
  let v = infer ctx' b in
  g ta v

and inferModalLam ctx mu p a e =
  ignore (extSet (infer ctx a)); let t = eval ctx a in
  ignore (infer (upLocalMode ctx mu p t (Var (p, t))) e);
  VModalPi (mu, t, (p, fun x -> inferV (eval (upLocalMode ctx mu p t x) e)))

and inferExt ctx p =
  let (_, t0, t1) = extExt (infer ctx p) in
  let u = inferV t0 in ignore (extSet u); implv t0 (implv t1 u)

and inferPath ctx p =
  let (_, t0, t1) = extPathP (infer ctx p) in
  (* path cannot connect different universes, so if one endpoint is in U, then so other *)
  let u = inferV t0 in ignore (extSet u); implv t0 (implv t1 u)

and inferTransport ctx p i =
  check ctx i VI;
  let u0 = appFormulaE ctx p ezero in
  let u1 = appFormulaE ctx p eone in
  let (t, _, _) = extPathP (infer ctx p) in
  ignore (extKan (inferV (appFormula t (Var (freshName "ι", VI)))));
  let (j, e, v) = freshDim () in let ctx' = upLocal ctx j VI v in
  (* Check that p is constant at i = 1 *)
  List.iter (fun phi -> let rho = faceEnv phi ctx' in
    eqNf (appFormulaE rho p ezero) (appFormulaE rho p e))
    (solve (eval ctx i) One);
  implv u0 u1
