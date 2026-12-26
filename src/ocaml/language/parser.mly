%{ open Language.Spec
   open Printer
   open Module
   open Prefs

  let ident x = Ident (x, 0L)

  let getVar x =
    let xs = [
        ("I",         EI);
        ("0",         EDir Zero);
        ("1",         EDir One);
        ("Δ¹",        ED1);
        ("0d",        EDDir Zero);
        ("1d",        EDDir One);
        ("𝟎",         EEmpty);
        ("empty",     EEmpty);
        ("𝟏",         EUnit);
        ("unit",      EUnit);
        ("★",         EStar);
        ("star",      EStar);
        ("𝟐",         EBool);
        ("bool",      EBool);
        ("0₂",        EFalse);
        ("1₂",        ETrue);
        ("false",     EFalse);
        ("true",      ETrue);
        ("__nat",     ENat);
        ("__zero",    EZero);
        ("__succ",    ELam (ENat, (ident "n", ESucc (EVar (ident "n"))))) ] in
    match List.assoc_opt x xs with Some e -> e | None -> decl x

  let rec telescope ctor e : tele list -> exp = function
    | []           -> e
    | (p, a) :: xs -> ctor p a (telescope ctor e xs)

  let rec mtelescope ctor mctor e : (modality option * ident * exp) list -> exp = function
    | []                 -> e
    | (None, p, a) :: xs -> ctor p a (mtelescope ctor mctor e xs)
    | (Some mu, p, a) :: xs -> mctor mu p a (mtelescope ctor mctor e xs)

  let rec pLam e : ident list -> exp = function [] -> e | x :: xs -> EPLam (ELam (EI, (x, pLam e xs)))
  let rec dLam e : ident list -> exp = function [] -> e | x :: xs -> EDLam (ELam (ED1, (x, dLam e xs)))

  type formula =
    | Falsehood
    | Equation of ident * dir
    | Truth

  let extEquation : formula -> ident * dir = function
    | Equation (x, d) -> (x, d)
    | _               -> raise (Failure "extEquation")

  let face p e d : formula = match getVar p, e, getDir d with
    | EVar x,  "=", d  -> Equation (x, d)
    | EDir d1, "=", d2 -> if d1 = d2 then Truth else Falsehood
    | _,       _,   _  -> failwith "invalid face"

  let parseFace xs =
    if List.mem Falsehood xs then None
    else if List.mem Truth xs then Some eps
    else Some (Env.of_seq (Seq.map extEquation (List.to_seq xs)))

  let parsePartial (xs, e) = Option.map (fun ys -> (ys, e)) (parseFace xs)
%}

%token <string> IDENT
%token <Z.t> KAN
%token <Z.t> PRE
%token <string> EXT
%token LPARENS RPARENS LSQ RSQ
%token COMMA COLON IRREF EOF HOLE
%token DEFEQ PROD ARROW DOT LAM
%token MODULE WHERE IMPORT DEF AXIOM
%token SIGMA PI OPTION PLUGIN LT GT
%token APPFORMULA PATHP TRANSP HCOMP
%token PARTIAL PARTIALP MAP INC OUC
%token AND OR NEGATE
%token ID REF IDJ
%token GLUE GLUEELEM UNGLUE
%token INDEMPTY INDUNIT INDBOOL
%token W INDW SUP
%token IM INF JOIN INDIM
%token FLA FLAUNIT FLACOUNIT INDFLA
%token COLON_FLAT COLON_OP COLON_SHARP COLON_ID
%token OPMOD OPIN OPELIM
%token DAND DOR HOMP DAPP DLT DGT
%token COEQU IOTA2 RESP INDCOEQU DISC BASE HUB SPOKE INDDISC
%token NAT ZERO SUCC INDNAT

%left APPFORMULA DAPP
%left OR DOR
%left AND DAND
%right ARROW
%right PROD

%nonassoc NEGATE
%nonassoc DOT

%start <Module.file> file
%start <Module.command> repl

%%

any_ident:
  | IDENT { $1 }
  | FLA { "\xE2\x99\xAD" }
  | FLAUNIT { "\xE2\x99\xAD-unit" }
  | FLACOUNIT { "\xE2\x99\xAD-counit" }
  | INDFLA { "ind-\xE2\x99\xAD" }
  | IM { "\xE2\x84\x91" }
  | INF { "\xE2\x84\x91-unit" }
  | JOIN { "\xE2\x84\x91-join" }
  | INDIM { "ind-\xE2\x84\x91" }
  | INDEMPTY { "ind-empty" }
  | INDUNIT { "ind-unit" }
  | INDBOOL { "ind-bool" }
  | NAT { "__nat" }
  | ZERO { "__zero" }
  | SUCC { "__succ" }
  | INDNAT { "__ind_nat" }

ident : IRREF { Irrefutable } | any_ident { ident $1 }
vars : ident+ { $1 }
lense : LPARENS vars COLON exp2 RPARENS { List.map (fun x -> (x, $4)) $2 }
mlense :
  | LPARENS vars COLON exp2 RPARENS { List.map (fun x -> (None, x, $4)) $2 }
  | LPARENS vars COLON_FLAT exp2 RPARENS { List.map (fun x -> (Some MFlat, x, $4)) $2 }
  | LPARENS vars COLON_OP exp2 RPARENS { List.map (fun x -> (Some MOp, x, $4)) $2 }
  | LPARENS vars COLON_SHARP exp2 RPARENS { List.map (fun x -> (Some MSharp, x, $4)) $2 }
  | LPARENS vars COLON_ID exp2 RPARENS { List.map (fun x -> (Some MId, x, $4)) $2 }
telescope : lense telescope { List.append $1 $2 } | lense { $1 }
mtelescope : mlense mtelescope { List.append $1 $2 } | mlense { $1 }
params : mtelescope { $1 } | { [] }
path : IDENT { getPath $1 }
face : LPARENS IDENT IDENT IDENT RPARENS { face $2 $3 $4 }
part : face+ ARROW exp2 { ($1, $3) }
file : MODULE any_ident WHERE line* EOF { ($2, $4) }
line : IMPORT path+ { Import $2 } | PLUGIN path { Plugin $2 } | OPTION any_ident any_ident { Option ($2, $3) } | declarations { Decl $1 }
repl : COLON IDENT exp2 EOF { Command ($2, $3) } | COLON IDENT EOF { Action $2 } | exp2 EOF { Eval $1 } | EOF { Nope }
exp1 : exp2 COMMA exp1 { EPair (ref None, $1, $3) } | exp2 { $1 }

exp2:
  | LAM mtelescope COMMA exp2 { mtelescope eLam eModalLam $4 $2 }
  | PI mtelescope COMMA exp2 { mtelescope ePi eModalPi $4 $2 }
  | SIGMA telescope COMMA exp2 { telescope eSig $4 $2 }
  | W telescope COMMA exp2 { telescope eW $4 $2 }
  | LT vars GT exp2 { pLam $4 $2 }
  | DLT vars DGT exp2 { dLam $4 $2 }
  | exp3 { $1 }

exp3:
  | exp3 APPFORMULA exp3 { EAppFormula ($1, $3) }
  | exp3 DAPP exp3 { EDApp ($1, $3) }
  | exp3 ARROW exp3 { impl $1 $3 }
  | exp3 PROD exp3 { prod $1 $3 }
  | exp3 AND exp3 { EAnd ($1, $3) }
  | exp3 OR exp3 { EOr ($1, $3) }
  | exp3 DAND exp3 { EDAnd ($1, $3) }
  | exp3 DOR exp3 { EDOr ($1, $3) }
  | exp4 { $1 }

exp4 :
  | exp4 exp6 { EApp ($1, $2) }
  | ID exp6 { EId $2 }
  | REF exp6 { ERef $2 }
  | IDJ exp6 { EJ $2 }
  | INC exp6 exp6 { EInc ($2, $3) }
  | OUC exp6 { EOuc $2 }
  | PATHP exp6 { EPathP $2 }
  | TRANSP exp6 exp6 { ETransp ($2, $3) }
  | HCOMP exp6 exp6 exp6 exp6 { EHComp ($2, $3, $4, $5) }
  | PARTIAL exp6 { EPartial $2 }
  | PARTIALP exp6 exp6 { EPartialP ($2, $3) }
  | GLUE exp6 { EGlue $2 }
  | GLUEELEM exp6 exp6 exp6 { EGlueElem ($2, $3, $4) }
  | UNGLUE exp6 exp6 exp6 { EUnglue ($2, $3, $4) }
  | INDEMPTY exp6 { EIndEmpty $2 }
  | INDUNIT exp6 { EIndUnit $2 }
  | INDBOOL exp6 { EIndBool $2 }
  | INDNAT exp6 exp6 exp6 { EIndNat ($2, $3, $4) }
  | SUP exp6 exp6 { ESup ($2, $3) }
  | INDW exp6 exp6 exp6 { EIndW ($2, $3, $4) }
  | IM exp6 { EIm $2 }
  | INF exp6 { EInf $2 }
  | INDIM exp6 exp6 { EIndIm ($2, $3) }
  | JOIN exp6 { EJoin $2 }
  | FLA exp6 { EFla $2 }
  | FLAUNIT exp6 { EFlaUnit $2 }
  | FLACOUNIT exp6 { EFlaCounit $2 }
  | INDFLA exp6 exp6 { EIndFla ($2, $3) }
  | OPMOD exp6 { EOp $2 }
  | OPIN exp6 { EOpIntro $2 }
  | OPELIM exp6 { EOpElim $2 }
  | HOMP exp6 { EExt $2 }
  | COEQU exp6 exp6 exp6 exp6 { ECoequ ($2, $3, $4, $5) }
  | IOTA2 exp6 exp6 exp6 exp6 exp6 { EIota2 ($2, $3, $4, $5, $6) }
  | RESP exp6 exp6 exp6 exp6 exp6 { EResp ($2, $3, $4, $5, $6) }
  | INDCOEQU exp6 exp6 exp6 exp6 exp6 exp6 exp6 { EIndCoequ ($2, $3, $4, $5, $6, $7, $8) }
  | DISC exp6 exp6 { EDisc ($2, $3) }
  | BASE exp6 exp6 exp6 { EBase ($2, $3, $4) }
  | HUB exp6 exp6 exp6 { EHub ($2, $3, $4) }
  | SPOKE exp6 exp6 exp6 exp6 { ESpoke ($2, $3, $4, $5) }
  | INDDISC exp6 exp6 exp6 exp6 exp6 exp6 { EIndDisc ($2, $3, $4, $5, $6, $7) }
  | exp5 { $1 }

exp5:
  | exp6 LSQ exp2 MAP exp2 RSQ { ESub ($1, $3, $5) }
  | exp6 { $1 }

exp6:
  | HOLE { EHole }
  | PRE { EPre $1 }
  | KAN { EKan $1 }
  | exp6 DOT IDENT { match $3 with | "1" -> EFst $1 | "2" -> ESnd $1 | field -> EField ($1, field) }
  | NEGATE exp6 { ENeg $2 }
  | LSQ separated_list(COMMA, part) RSQ { ESystem (System.of_seq (Seq.filter_map parsePartial (List.to_seq $2))) }
  | LPARENS exp1 RPARENS { $2 }
  | NAT { getVar "__nat" }
  | ZERO { getVar "__zero" }
  | SUCC { getVar "__succ" }
  | IDENT { getVar $1 }

declarations:
  | DEF any_ident params COLON exp2 DEFEQ exp2 { Def ($2, Some (mtelescope ePi eModalPi $5 $3), mtelescope eLam eModalLam $7 $3) }
  | DEF any_ident params COLON exp2 DEFEQ EXT { Ext ($2, mtelescope ePi eModalPi $5 $3, $7) }
  | DEF any_ident params DEFEQ exp2 { Def ($2, None, mtelescope eLam eModalLam $5 $3) }
  | AXIOM any_ident params COLON exp2 { Axiom ($2, mtelescope ePi eModalPi $5 $3) }

decl:
  | DEF any_ident params COLON exp2 DEFEQ exp2 { EDef ($2, List.map (fun (_, p, a) -> (p, a)) $3, $5, $7) }
  | DEF any_ident params DEFEQ exp2 { EDef ($2, List.map (fun (_, p, a) -> (p, a)) $3, EHole, $5) }
  | AXIOM any_ident params COLON exp2 { EDef ($2, List.map (fun (_, p, a) -> (p, a)) $3, $5, EHole) }
