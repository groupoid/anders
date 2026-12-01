open Language.Spec

type scope = Local | Global

type value =
  | VKan of Z.t | VPre of Z.t
  | Var of ident * value | VHole
  | VPi of value * clos | VLam of value * clos | VApp of value * value
  | VSig of value * clos | VPair of tag * value * value | VFst of value | VSnd of value
  | VId of value | VRef of value | VJ of value
  | VPathP of value | VPLam of value | VAppFormula of value * value
  | VI | VDir of dir | VAnd of value * value | VOr of value * value | VNeg of value
  | VTransp of value * value | VHComp of value * value * value * value
  | VPartialP of value * value | VSystem of value System.t
  | VSub of value * value * value | VInc of value * value | VOuc of value
  | VGlue of value | VGlueElem of value * value * value | VUnglue of value * value * value
  | VEmpty | VIndEmpty of value
  | VUnit | VStar | VIndUnit of value
  | VBool | VFalse | VTrue | VIndBool of value
  | W of value * clos | VSup of value * value | VIndW of value * value * value
  | VNat | VZero | VSucc of value | VIndNat of value * value * value
  | VCoequ of value * value * value * value | VIota2 of value * value * value * value * value
  | VResp of value * value * value * value * value | VIndCoequ of value * value * value * value * value * value * value
  | VDisc of value * value | VBase of value * value * value | VHub of value * value * value | VSpoke of value * value * value * value | VIndDisc of value * value * value * value * value * value
  | VIm of value | VInf of value | VIndIm of value * value | VJoin of value
  | VFla of value | VFlaUnit of value | VFlaCounit of value | VIndFla of value * value
and clos = ident * (value -> value)

type term = Exp of exp | Value of value

and record = scope * term * term * term

and ctx = { globals : record Env.t; locals : record Env.t }

let empty_ctx : ctx = { globals = Env.empty; locals = Env.empty }

let ctx_find_opt x ctx =
  match Env.find_opt x ctx.locals with
  | Some _ as r -> r
  | None -> Env.find_opt x ctx.globals

let ctx_mem x ctx = Env.mem x ctx.locals || Env.mem x ctx.globals

let dir d = VDir d
let dim i = Var (i, VI)
let vzero = VDir Zero
let vone  = VDir One

let isOne i = VApp (VApp (VId VI, VDir One), i)
let extFace x e = e (List.map (fun (p, v) -> Var (p, isOne v)) x)

let upVar p x m = match p with Irrefutable -> m | _ -> Env.add p x m
let upLocal ctx p t v = { ctx with locals = upVar p (Local, Exp EHole, Value t, Value v) ctx.locals }
let upGlobal ctx p t v = { ctx with globals = upVar p (Global, Exp EHole, Value t, Value v) ctx.globals }

let isGlobal : record -> bool = function Global, _, _, _ -> false | Local, _, _, _ -> true
let freshVar ns n = match Env.find_opt n ns with Some x -> x | None -> n
let mapFace fn phi = Env.fold (fun p d -> Env.add (fn p) d) phi Env.empty
let freshFace ns = mapFace (freshVar ns)

exception Internal of error
exception IncompatibleFaces

module IdentSet = Set.Make(Ident)

let ident_hash = function
  | Irrefutable -> 17
  | Ident (s, 0L) -> Hashtbl.hash s
  | Ident (_, id) -> (Int64.to_int id) * 2654435761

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
  | VHole -> 32
  | v -> Hashtbl.hash_param 4 16 v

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

let rec mark_closed v =
  if not (PhysTbl.mem closed_tbl v) then begin
    PhysTbl.add closed_tbl v ();
    match v with
    | VPair (_, a, b) -> mark_closed a; mark_closed b
    | _ -> ()
  end

let rec get_support v =
  match v with
  | VKan _ | VPre _ | VHole | VI | VDir _
  | VEmpty | VUnit | VStar | VBool | VFalse | VTrue | VNat | VZero -> IdentSet.empty
  | _ ->
  let h = (val_hash v) land (support_cache_size - 1) in
  let (v', s) = support_cache.(h) in
  if v == v' then s else
  if PhysTbl.mem closed_tbl v then (support_cache.(h) <- (v, IdentSet.empty); IdentSet.empty) else
  let s = support v in
  support_cache.(h) <- (v, s);
  s

and support = function
  | VKan _ | VPre _ | VHole | VI | VDir _
  | VEmpty | VUnit | VStar | VBool | VFalse | VTrue | VNat | VZero -> IdentSet.empty
  | Var (x, t) -> IdentSet.add x (get_support t)
  | VPi (t, (x, g)) | VLam (t, (x, g)) | VSig (t, (x, g)) | W (t, (x, g)) ->
    IdentSet.union (get_support t) (IdentSet.remove x (get_support (g (Var (x, VI)))))
  | VApp (f, x) | VPair (_, f, x) | VPartialP (f, x) | VAppFormula (f, x)
  | VTransp (f, x) | VAnd (f, x) | VOr (f, x) | VInc (f, x) | VSup (f, x)
  | VIndIm (f, x) | VIndFla (f, x) -> IdentSet.union (get_support f) (get_support x)
  | VFst v | VSnd v | VId v | VRef v | VJ v | VPathP v | VPLam v
  | VIndEmpty v | VIndUnit v | VIndBool v | VSucc v | VIm v | VInf v
  | VJoin v | VFla v | VFlaUnit v | VFlaCounit v | VOuc v | VGlue v -> get_support v
  | VSystem ts -> System.fold (fun mu v acc ->
    let acc = Env.fold (fun x _ s -> IdentSet.add x s) mu acc in
    IdentSet.union acc (get_support v)) ts IdentSet.empty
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
