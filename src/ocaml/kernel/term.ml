open Language.Spec

module IdentSet = Set.Make(Ident)

type scope = Local | Global

type value =
  | VKan of Z.t | VPre of Z.t
  | Var of ident * value | VHole
  | VPi of value * clos | VLam of value * clos | VApp of value * value
  | VSig of value * clos | VPair of tag * value * value | VLazySnd of int * tag * value * value Lazy.t * IdentSet.t Lazy.t | VFst of value | VSnd of value
  | VId of value | VRef of value | VJ of value
  | VPathP of value | VPLam of value | VAppFormula of value * value
  | VI | VDir of dir | VAnd of value * value | VOr of value * value | VNeg of value
  | VTransp of value * value | VHComp of value * value * value * value
  | VPartialP of value * value | VSystem of face System.t
  | VSub of value * value * value | VInc of value * value | VOuc of value
  | VGlue of value | VGlueElem of value * value * value | VUnglue of value * value * value
  | VEmpty | VIndEmpty of value
  | VUnit | VStar | VIndUnit of value
  | VBool | VFalse | VTrue | VIndBool of value
  | W of value * clos | VSup of value * value | VIndW of value * value * value
  | VNat | VZero | VSucc of value | VPred of value | VIndNat of value * value * value
  | VCoequ of value * value * value * value | VIota2 of value * value * value * value * value
  | VResp of value * value * value * value * value | VIndCoequ of value * value * value * value * value * value * value
  | VDisc of value * value | VBase of value * value * value | VHub of value * value * value | VSpoke of value * value * value * value | VIndDisc of value * value * value * value * value * value
  | VIm of value | VInf of value | VIndIm of value * value | VJoin of value
  | VFla of value | VFlaUnit of value | VFlaCounit of value | VIndFla of value * value
  | VModalPi of modality * value * clos | VModalLam of modality * value * clos
  | VOp of value | VOpIntro of value | VOpElim of value
  | VD1 | VDDir of dir | VDAnd of value * value | VDOr of value * value
  | VExt of value | VDLam of value | VDApp of value * value
and face = int * IdentSet.t * value Lazy.t
and clos = ident * (value -> value)

type term = Exp of exp | Value of value | Lazy of record Env.t * exp * value option ref

and record = scope * term * term * term

and ctx = {
  globals : record Env.t;
  locals : record Env.t;
  modes : modality Env.t;
  locks : modality list;
  lock_depth : int Env.t;
}

let empty_ctx : ctx = {
  globals = Env.empty;
  locals = Env.empty;
  modes = Env.empty;
  locks = [];
  lock_depth = Env.empty;
}

let mode_comp m1 m2 = match m1, m2 with
  | MId, m | m, MId -> m
  | MOp, MOp -> MId
  | MFlat, _ | _, MFlat -> MFlat
  | MSharp, MOp | MOp, MSharp -> MSharp
  | MSharp, MSharp -> MSharp

let mode_comp_list ls = List.fold_left mode_comp MId ls

let mode_leq nu mu = match nu, mu with
  | MFlat, _ -> true
  | MId, (MId | MSharp) -> true
  | MOp, MOp -> true
  | MSharp, MSharp -> true
  | _ -> false

let rec take_n n xs =
  if n <= 0 then []
  else match xs with [] -> [] | y :: ys -> y :: take_n (n - 1) ys

let lock_ctx mu ctx = { ctx with locks = mu :: ctx.locks }

let is_op_flipped ctx = mode_comp_list ctx.locks = MOp

let ctx_find_opt x ctx =
  match Env.find_opt x ctx.locals with
  | Some _ as r -> r
  | None -> Env.find_opt x ctx.globals

let ctx_mem x ctx = Env.mem x ctx.locals || Env.mem x ctx.globals

let dir d = VDir d
let dim i = Var (i, VI)
let vzero = VDir Zero
let vone  = VDir One
let vzero_d = VDDir Zero
let vone_d  = VDDir One

let isOne i = VApp (VApp (VId VI, VDir One), i)
let extFace x e = e (List.map (fun (p, v) -> Var (p, isOne v)) x)

let upVar p x m = match p with Irrefutable -> m | _ -> Env.add p x m
let upLocalMode ctx mu p t v =
  let d = List.length ctx.locks in
  { ctx with
    locals = upVar p (Local, Exp EHole, Value t, Value v) ctx.locals;
    modes = (match p with Irrefutable -> ctx.modes | _ -> Env.add p mu ctx.modes);
    lock_depth = (match p with Irrefutable -> ctx.lock_depth | _ -> Env.add p d ctx.lock_depth) }
let upLocal ctx p t v = upLocalMode ctx MId p t v
let upGlobal ctx p t v = { ctx with globals = upVar p (Global, Exp EHole, Value t, Value v) ctx.globals }

let isGlobal : record -> bool = function Global, _, _, _ -> false | Local, _, _, _ -> true
let freshVar ns n = match Env.find_opt n ns with Some x -> x | None -> n
let mapFace fn phi = Env.fold (fun p d -> Env.add (fn p) d) phi Env.empty
let freshFace ns = mapFace (freshVar ns)

exception Internal of error
exception IncompatibleFaces

let ident_hash = function
  | Irrefutable -> 17
  | Ident (s, 0L) -> Hashtbl.hash s
  | Ident (_, id) -> (Int64.to_int id) * 2654435761

let face_key_hash mu =
  Env.fold (fun x d acc ->
    let bit = match d with Zero -> 1 | One -> 3 in
    (acc * 131) lxor (ident_hash x) lxor bit) mu 0

let next_lazy_id = ref 0
let fresh_lazy_id () = incr next_lazy_id; !next_lazy_id

let mk_lazy_snd r a lz s2 = VLazySnd (fresh_lazy_id (), r, a, lz, s2)
let mk_face supp lz = (fresh_lazy_id (), supp, lz)

let rec val_hash_d depth = function
  | VKan u -> 1 + Z.hash u
  | VPre u -> 2 + Z.hash u
  | Var (id, _) -> 3 + ident_hash id
  | VLam (_, (id, _)) -> 5 + ident_hash id
  | VPi  (_, (id, _)) -> 6 + ident_hash id
  | VSig (_, (id, _)) -> 7 + ident_hash id
  | W    (_, (id, _)) -> 8 + ident_hash id
  | VApp (f, x) ->
    if depth <= 0 then 9
    else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 9
  | VPair (_, a, b) ->
    if depth <= 0 then 10
    else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 10
  | VLazySnd (id, _, a, _, _) ->
    if depth <= 0 then 10 lxor (id * 2654435761)
    else ((val_hash_d (depth - 1) a) * 31) lxor (id * 2654435761) lxor 10
  | VFst v -> if depth <= 0 then 11 else (val_hash_d (depth - 1) v) * 31 + 11
  | VSnd v -> if depth <= 0 then 12 else (val_hash_d (depth - 1) v) * 31 + 12
  | VAppFormula (f, x) ->
    if depth <= 0 then 13
    else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 13
  | VPLam v -> if depth <= 0 then 14 else (val_hash_d (depth - 1) v) * 31 + 14
  | VPathP v -> if depth <= 0 then 15 else (val_hash_d (depth - 1) v) * 31 + 15
  | VHComp (_, r, _, u0) ->
    if depth <= 0 then 16
    else ((val_hash_d (depth - 1) r) * 31) lxor (val_hash_d (depth - 1) u0) lxor 16
  | VDir Zero -> 17 | VDir One -> 18 | VI -> 19
  | VAnd (a, b) -> if depth <= 0 then 20 else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 20
  | VOr (a, b) -> if depth <= 0 then 21 else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 21
  | VNeg a -> if depth <= 0 then 22 else (val_hash_d (depth - 1) a) * 31 + 22
  | VEmpty -> 23 | VUnit -> 24 | VStar -> 25 | VBool -> 26 | VFalse -> 27 | VTrue -> 28 | VNat -> 29 | VZero -> 30
  | VSucc v -> if depth <= 0 then 31 else (val_hash_d (depth - 1) v) * 31 + 31
  | VPred v -> if depth <= 0 then 53 else (val_hash_d (depth - 1) v) * 31 + 53
  | VHole -> 32
  | VCoequ (a, b, f, g) ->
    if depth <= 0 then 33
    else ((val_hash_d (depth - 1) a) * 31) lxor ((val_hash_d (depth - 1) b) * 17) lxor ((val_hash_d (depth - 1) f) * 13) lxor (val_hash_d (depth - 1) g) lxor 33
  | VIota2 (_, _, _, _, c) ->
    if depth <= 0 then 34 else (val_hash_d (depth - 1) c) * 31 + 34
  | VResp (_, _, _, _, c) ->
    if depth <= 0 then 35 else (val_hash_d (depth - 1) c) * 31 + 35
  | VIndCoequ (_, _, _, _, x, i, p) ->
    if depth <= 0 then 36
    else ((val_hash_d (depth - 1) x) * 31) lxor ((val_hash_d (depth - 1) i) * 17) lxor (val_hash_d (depth - 1) p) lxor 36
  | VDisc (s, a) ->
    if depth <= 0 then 37 else ((val_hash_d (depth - 1) s) * 31) lxor (val_hash_d (depth - 1) a) lxor 37
  | VBase (_, _, x) ->
    if depth <= 0 then 38 else (val_hash_d (depth - 1) x) * 31 + 38
  | VHub (_, _, f) ->
    if depth <= 0 then 39 else (val_hash_d (depth - 1) f) * 31 + 39
  | VSpoke (_, _, f, x) ->
    if depth <= 0 then 40 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 40
  | VIndDisc (_, _, x, nc, nh, ns) ->
    if depth <= 0 then 41
    else ((val_hash_d (depth - 1) x) * 31) lxor ((val_hash_d (depth - 1) nc) * 17) lxor ((val_hash_d (depth - 1) nh) * 13) lxor (val_hash_d (depth - 1) ns) lxor 41
  | VTransp (p, i) ->
    if depth <= 0 then 42 else ((val_hash_d (depth - 1) p) * 31) lxor (val_hash_d (depth - 1) i) lxor 42
  | VSub (a, i, u) ->
    if depth <= 0 then 43 else ((val_hash_d (depth - 1) a) * 31) lxor ((val_hash_d (depth - 1) i) * 17) lxor (val_hash_d (depth - 1) u) lxor 43
  | VId v -> if depth <= 0 then 44 else (val_hash_d (depth - 1) v) * 31 + 44
  | VRef v -> if depth <= 0 then 45 else (val_hash_d (depth - 1) v) * 31 + 45
  | VJ v -> if depth <= 0 then 46 else (val_hash_d (depth - 1) v) * 31 + 46
  | VIndNat (c, z, s) ->
    if depth <= 0 then 47 else ((val_hash_d (depth - 1) c) * 31) lxor ((val_hash_d (depth - 1) z) * 17) lxor (val_hash_d (depth - 1) s) lxor 47
  | VIndBool v -> if depth <= 0 then 48 else (val_hash_d (depth - 1) v) * 31 + 48
  | VIndUnit v -> if depth <= 0 then 49 else (val_hash_d (depth - 1) v) * 31 + 49
  | VIndEmpty v -> if depth <= 0 then 50 else (val_hash_d (depth - 1) v) * 31 + 50
  | VSup (a, b) -> if depth <= 0 then 51 else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 51
  | VIndW (a, b, c) ->
    if depth <= 0 then 52 else ((val_hash_d (depth - 1) a) * 31) lxor ((val_hash_d (depth - 1) b) * 17) lxor (val_hash_d (depth - 1) c) lxor 52
  | VSystem ts ->
    System.fold (fun mu (id, _, _) acc ->
      (acc * 31) lxor (face_key_hash mu) lxor (id * 2654435761)) ts 54
  | VPartialP (f, x) ->
    if depth <= 0 then 55 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 55
  | VInc (f, x) ->
    if depth <= 0 then 56 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 56
  | VOuc v -> if depth <= 0 then 57 else (val_hash_d (depth - 1) v) * 31 + 57
  | VGlue v -> if depth <= 0 then 58 else (val_hash_d (depth - 1) v) * 31 + 58
  | VGlueElem (a, i, u) ->
    if depth <= 0 then 59 else ((val_hash_d (depth - 1) a) * 31) lxor ((val_hash_d (depth - 1) i) * 17) lxor (val_hash_d (depth - 1) u) lxor 59
  | VUnglue (a, i, u) ->
    if depth <= 0 then 60 else ((val_hash_d (depth - 1) a) * 31) lxor ((val_hash_d (depth - 1) i) * 17) lxor (val_hash_d (depth - 1) u) lxor 60
  | VIm v -> if depth <= 0 then 61 else (val_hash_d (depth - 1) v) * 31 + 61
  | VInf v -> if depth <= 0 then 62 else (val_hash_d (depth - 1) v) * 31 + 62
  | VIndIm (f, x) ->
    if depth <= 0 then 63 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 63
  | VJoin v -> if depth <= 0 then 64 else (val_hash_d (depth - 1) v) * 31 + 64
  | VFla v -> if depth <= 0 then 65 else (val_hash_d (depth - 1) v) * 31 + 65
  | VFlaUnit v -> if depth <= 0 then 66 else (val_hash_d (depth - 1) v) * 31 + 66
  | VFlaCounit v -> if depth <= 0 then 67 else (val_hash_d (depth - 1) v) * 31 + 67
  | VIndFla (f, x) ->
    if depth <= 0 then 68 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 68
  | VModalPi (_, _, (id, _)) -> 69 + ident_hash id
  | VModalLam (_, _, (id, _)) -> 70 + ident_hash id
  | VOp v -> if depth <= 0 then 71 else (val_hash_d (depth - 1) v) * 31 + 71
  | VOpIntro v -> if depth <= 0 then 72 else (val_hash_d (depth - 1) v) * 31 + 72
  | VOpElim v -> if depth <= 0 then 73 else (val_hash_d (depth - 1) v) * 31 + 73
  | VD1 -> 74 | VDDir Zero -> 75 | VDDir One -> 76
  | VDAnd (a, b) -> if depth <= 0 then 77 else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 77
  | VDOr (a, b) -> if depth <= 0 then 78 else ((val_hash_d (depth - 1) a) * 31) lxor (val_hash_d (depth - 1) b) lxor 78
  | VExt v -> if depth <= 0 then 79 else (val_hash_d (depth - 1) v) * 31 + 79
  | VDLam v -> if depth <= 0 then 80 else (val_hash_d (depth - 1) v) * 31 + 80
  | VDApp (f, x) -> if depth <= 0 then 81 else ((val_hash_d (depth - 1) f) * 31) lxor (val_hash_d (depth - 1) x) lxor 81

let val_hash v = val_hash_d 3 v

module PhysTbl = Hashtbl.Make(struct
  type t = value
  let equal = (==)
  let hash = val_hash
end)

let closed_tbl : unit PhysTbl.t = PhysTbl.create 4096

let support_cache_size = 131072
let support_cache = Array.make support_cache_size (VHole, IdentSet.empty)
let support_cache_idx = ref 0
let in_support = ref 0
let c_sup_hit = ref 0
let c_sup_miss = ref 0
let c_sup_lam = ref 0

let is_closed v = PhysTbl.mem closed_tbl v

let clear_term_caches () =
  PhysTbl.clear closed_tbl;
  Array.fill support_cache 0 support_cache_size (VHole, IdentSet.empty)

let rec mark_closed v =
  if not (PhysTbl.mem closed_tbl v) then begin
    PhysTbl.add closed_tbl v ();
    match v with
    | VPair (_, a, b) -> mark_closed a; mark_closed b
    | VLazySnd (_, _, a, _, _) -> mark_closed a
    | _ -> ()
  end

let rec get_support v =
  match v with
  | VKan _ | VPre _ | VHole | VI | VDir _ | VD1 | VDDir _
  | VEmpty | VUnit | VStar | VBool | VFalse | VTrue | VNat | VZero -> IdentSet.empty
  | _ ->
  let h0 = (val_hash v) land (support_cache_size - 8) in
  let h1 = h0 + 1 in let h2 = h0 + 2 in let h3 = h0 + 3 in
  let h4 = h0 + 4 in let h5 = h0 + 5 in let h6 = h0 + 6 in let h7 = h0 + 7 in
  let (v0, s0) = support_cache.(h0) in if v == v0 then (incr c_sup_hit; s0) else
  let (v1, s1) = support_cache.(h1) in if v == v1 then (incr c_sup_hit; s1) else
  let (v2, s2) = support_cache.(h2) in if v == v2 then (incr c_sup_hit; s2) else
  let (v3, s3) = support_cache.(h3) in if v == v3 then (incr c_sup_hit; s3) else
  let (v4, s4) = support_cache.(h4) in if v == v4 then (incr c_sup_hit; s4) else
  let (v5, s5) = support_cache.(h5) in if v == v5 then (incr c_sup_hit; s5) else
  let (v6, s6) = support_cache.(h6) in if v == v6 then (incr c_sup_hit; s6) else
  let (v7, s7) = support_cache.(h7) in if v == v7 then (incr c_sup_hit; s7) else
  let s =
    if PhysTbl.mem closed_tbl v then (incr c_sup_miss; IdentSet.empty)
    else (incr c_sup_miss; support v) in
  support_cache.(h7) <- support_cache.(h6);
  support_cache.(h6) <- support_cache.(h5);
  support_cache.(h5) <- support_cache.(h4);
  support_cache.(h4) <- support_cache.(h3);
  support_cache.(h3) <- support_cache.(h2);
  support_cache.(h2) <- support_cache.(h1);
  support_cache.(h1) <- support_cache.(h0);
  support_cache.(h0) <- (v, s);
  s

and support = function
  | VKan _ | VPre _ | VHole | VI | VDir _ | VD1 | VDDir _
  | VEmpty | VUnit | VStar | VBool | VFalse | VTrue | VNat | VZero -> IdentSet.empty
  | Var (x, t) -> IdentSet.add x (get_support t)
  | VPi (t, (x, g)) | VLam (t, (x, g)) | VSig (t, (x, g)) | W (t, (x, g))
  | VModalPi (_, t, (x, g)) | VModalLam (_, t, (x, g)) ->
    incr c_sup_lam;
    incr in_support;
    let body = Fun.protect ~finally:(fun () -> decr in_support) (fun () -> g (Var (x, t))) in
    IdentSet.union (get_support t) (IdentSet.remove x (get_support body))
  | VApp (f, x) | VPair (_, f, x) | VPartialP (f, x) | VAppFormula (f, x)
  | VTransp (f, x) | VAnd (f, x) | VOr (f, x) | VInc (f, x) | VSup (f, x)
  | VIndIm (f, x) | VIndFla (f, x) | VDAnd (f, x) | VDOr (f, x) | VDApp (f, x) -> IdentSet.union (get_support f) (get_support x)
  | VFst v | VSnd v | VId v | VRef v | VJ v | VPathP v | VPLam v
  | VIndEmpty v | VIndUnit v | VIndBool v | VSucc v | VPred v | VIm v | VInf v
  | VJoin v | VFla v | VFlaUnit v | VFlaCounit v | VOuc v | VGlue v
  | VOp v | VOpIntro v | VOpElim v | VExt v | VDLam v -> get_support v
  | VLazySnd (_, _, a, _, s2) -> IdentSet.union (get_support a) (Lazy.force s2)
  | VSystem ts -> System.fold (fun mu (_, supp, _) acc ->
    let acc = Env.fold (fun x _ s -> IdentSet.add x s) mu acc in
    IdentSet.union acc supp) ts IdentSet.empty
  | VHComp (t, r, u, u0) -> IdentSet.union (get_support t) (IdentSet.union (get_support r) (IdentSet.union (get_support u) (get_support u0)))
  | VSub (a, i, u) | VGlueElem (a, i, u) | VUnglue (a, i, u) | VIndW (a, i, u) ->
    IdentSet.union (get_support a) (IdentSet.union (get_support i) (get_support u))
  | VCoequ (a, b, f, g) -> IdentSet.union (get_support a) (IdentSet.union (get_support b) (IdentSet.union (get_support f) (get_support g)))
  | VIota2 (a, b, f, g, c) | VResp (a, b, f, g, c) ->
    IdentSet.union (get_support a) (IdentSet.union (get_support b) (IdentSet.union (get_support f) (IdentSet.union (get_support g) (get_support c))))
  | VIndCoequ (a, b, f, g, x, i, p) ->
    IdentSet.union (get_support a) (IdentSet.union (get_support b) (IdentSet.union (get_support f) (IdentSet.union (get_support g) (IdentSet.union (get_support x) (IdentSet.union (get_support i) (get_support p))))))
  | VDisc (s, a) -> IdentSet.union (get_support s) (get_support a)
  | VBase (s, a, x) -> IdentSet.union (get_support s) (IdentSet.union (get_support a) (get_support x))
  | VHub (s, a, f) -> IdentSet.union (get_support s) (IdentSet.union (get_support a) (get_support f))
  | VSpoke (s, a, f, x) -> IdentSet.union (get_support s) (IdentSet.union (get_support a) (IdentSet.union (get_support f) (get_support x)))
  | VIndDisc (s, a, x, nc, nh, ns) ->
    IdentSet.union (get_support s) (IdentSet.union (get_support a) (IdentSet.union (get_support x) (IdentSet.union (get_support nc) (IdentSet.union (get_support nh) (get_support ns)))))
  | VIndNat (c, z, s) -> IdentSet.union (get_support c) (IdentSet.union (get_support z) (get_support s))
  | VNeg v -> get_support v

let force_face (_, _, lz) = Lazy.force lz

let strict_face v = mk_face (get_support v) (Lazy.from_val v)

let map_face f ts =
  System.map (fun face -> strict_face (f (force_face face))) ts

let drop_face nu supp =
  Env.fold (fun x _ acc -> IdentSet.remove x acc) nu supp

let act_support rho supp =
  IdentSet.fold (fun x acc ->
    match Env.find_opt x rho with
    | None -> IdentSet.add x acc
    | Some v -> IdentSet.union acc (get_support v))
    supp IdentSet.empty
