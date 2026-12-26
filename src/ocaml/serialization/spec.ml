type ident =
  | Irrefutable
  | Ident of string * int64

module Ident =
struct
  type t = ident
  let compare x y =
    match (x, y) with
    | Irrefutable, Irrefutable -> 0
    | Irrefutable, Ident _ -> -1
    | Ident _, Irrefutable -> 1
    | Ident (p, a), Ident (q, b) ->
      let c = Int64.compare a b in
      if c <> 0 then c else String.compare p q
end

module Env = Map.Make(Ident)

type dir = Zero | One

type modality = MId | MFlat | MOp | MSharp

module Dir =
struct
  type t = dir
  let compare a b =
    match a, b with
    | One, Zero -> 1
    | Zero, One -> -1
    | _, _      -> 0
end

type face = dir Env.t
let eps : face = Env.empty

module Face =
struct
  type t = face
  let compare = Env.compare Dir.compare
end

module System = Map.Make(Face)

type tag = (string option) ref

type exp =
  | EPre of Z.t | EKan of Z.t                                                          (* cosmos *)
  | EVar of ident | EHole                                                           (* variables *)
  | EPi of exp * (ident * exp) | ELam of exp * (ident * exp) | EApp of exp * exp           (* pi *)
  | ESig of exp * (ident * exp) | EPair of tag * exp * exp                              (* sigma *)
  | EFst of exp | ESnd of exp | EField of exp * string                    (* simga elims/records *)
  | EId of exp | ERef of exp | EJ of exp                                      (* strict equality *)
  | EPathP of exp | EPLam of exp | EAppFormula of exp * exp                     (* path equality *)
  | EI | EDir of dir | EAnd of exp * exp | EOr of exp * exp | ENeg of exp       (* CCHM interval *)
  | ETransp of exp * exp | EHComp of exp * exp * exp * exp                     (* Kan operations *)
  | EPartial of exp | EPartialP of exp * exp | ESystem of exp System.t      (* partial functions *)
  | ESub of exp * exp * exp | EInc of exp * exp | EOuc of exp                (* cubical subtypes *)
  | EGlue of exp | EGlueElem of exp * exp * exp | EUnglue of exp * exp * exp          (* glueing *)
  | EEmpty | EIndEmpty of exp                                                               (* 𝟎 *)
  | EUnit | EStar | EIndUnit of exp                                                         (* 𝟏 *)
  | EBool | EFalse | ETrue | EIndBool of exp                                                (* 𝟐 *)
  | EW of exp * (ident * exp) | ESup of exp * exp | EIndW of exp * exp * exp                (* W *)
  | ENat | EZero | ESucc of exp | EIndNat of exp * exp * exp                              (* Nat *)
  | ECoequ of exp * exp * exp * exp | EIota2 of exp * exp * exp * exp * exp       (* Coequalizer *)
  | EResp of exp * exp * exp * exp * exp | EIndCoequ of exp * exp * exp * exp * exp * exp * exp
  | EDisc of exp * exp | EBase of exp * exp * exp | EHub of exp * exp * exp              (* Disc *)
  | ESpoke of exp * exp * exp * exp | EIndDisc of exp * exp * exp * exp * exp * exp
  | EIm of exp | EInf of exp | EIndIm of exp * exp | EJoin of exp      (* Infinitesimal Modality *)
  | EFla of exp | EFlaUnit of exp | EFlaCounit of exp | EIndFla of exp * exp    (* Flat Modality *)
  | EModalPi of modality * exp * (ident * exp)                                  (* Modal Pi *)
  | EModalLam of modality * exp * (ident * exp)                                 (* Modal Lambda *)
  | EModalApp of modality * exp * exp                                           (* Modal App *)
  | EOp of exp | EOpIntro of exp | EOpElim of exp                               (* Opposite Modality *)
  | ED1 | EDDir of dir | EDAnd of exp * exp | EDOr of exp * exp                 (* Directed Interval Δ¹ *)
  | EExt of exp | EDLam of exp | EDApp of exp * exp                             (* Extension / Hom *)

type tele = ident * exp

let eLam p a b = ELam (a, (p, b))
let ePi  p a b = EPi  (a, (p, b))
let eSig p a b = ESig (a, (p, b))
let eW   p a b = EW   (a, (p, b))
let eModalLam mu p a b = EModalLam (mu, a, (p, b))
let eModalPi  mu p a b = EModalPi  (mu, a, (p, b))

let ezero = EDir Zero
let eone  = EDir One

let ident x = Ident (x, 0L)
let decl x = EVar (ident x)

let impl a b = EPi (a, (Irrefutable, b))
let prod a b = ESig (a, (Irrefutable, b))

(* Kernel Interface *)

type req =
  (* checker & evaluator *)
  | Check             of exp * exp
  | Infer             of exp
  | Eval              of exp
  | Conv              of exp * exp
  | Rollup            of exp
  | RestoreBundle     of req list
  | SaveBundle        of req list
  (* context *)
  | Def               of string * exp * exp
  | Assign            of string * exp * exp
  | Assume            of string * exp
  | Erase             of string
  | Wipe
  (* configuration *)
  | Set               of string * string
  | Version
  | Ping

type error =
  | Unknown           of string
  | Ineq              of exp * exp
  | ExpectedPi        of exp
  | ExpectedSig       of exp
  | ExpectedType      of exp
  | ExpectedKan       of exp
  | ExpectedPath      of exp
  | ExpectedSubtype   of exp
  | ExpectedSystem    of exp
  | ExpectedConj      of exp
  | ExpectedIm        of exp
  | ExpectedInf       of exp
  | ExpectedFla       of exp
  | ExpectedFlaUnit   of exp
  | ExpectedFlaCounit of exp
  | ExpectedModalPi   of exp
  | ExpectedOp        of exp
  | ExpectedExt       of exp
  | ModalLockViolation of ident * modality * modality
  | ExpectedGlue      of exp
  | ExpectedSup       of exp
  | DNFSolverError    of exp * dir
  | AlreadyDeclared   of string
  | VariableNotFound  of ident
  | InferError        of exp
  | Traceback         of error * (exp * exp) list
  | InvalidOpt        of string
  | InvalidOptValue   of string * string

type resp =
  | Version           of int64 * int64 * int64
  | Trace             of string * exp list
  | Hole              of exp * (ident * exp) list
  | Error             of error
  | Bool              of bool
  | Term              of exp
  | RestoreBundle     of req list
  | Pong
  | OK
