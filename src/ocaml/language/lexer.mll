{
  open Parser
  open Lexing

  let nextLine lexbuf =
    let pos = lexbuf.lex_curr_p in
    lexbuf.lex_curr_p <-
      { pos with pos_bol = pos.pos_cnum;
                 pos_lnum = pos.pos_lnum + 1 }

  let ten = Z.of_int 10

  let getLevel s =
    let res = ref Z.zero in let queue = Queue.of_seq (String.to_seq s) in
    let sym = Queue.take queue in if (sym <> 'U' && sym <> 'V') then
      failwith "invalid universe";

    while not (Queue.is_empty queue) do
      if (Queue.take queue <> '\xE2' ||
          Queue.take queue <> '\x82')
      then failwith "invalid universe level while lexing";

      let value = Char.code (Queue.take queue) - 0x80 in
      res := Z.add (Z.mul !res ten) (Z.of_int value)
    done; !res
}

let lat1   = [^ '\t' ' ' '\r' '\n' '(' ')' '[' ']' ':' '.' ',' '<' '>']
let beg    = lat1 # '-'
let bytes2 = ['\192'-'\223']['\128'-'\191']
let bytes3 = ['\224'-'\239']['\128'-'\191']['\128'-'\191']
let bytes4 = ['\240'-'\247']['\128'-'\191']['\128'-'\191']['\128'-'\191']

let nl            = "\r\n"|"\r"|"\n"
let inlineComment = "--" [^ '\n' '\r']* (nl|eof)

let utf8    = lat1|bytes2|bytes3|bytes4
let ident   = beg utf8*
let ws      = ['\t' ' ']

let defeq = ":="  | "\xE2\x89\x94" | "\xE2\x89\x9C" (* ≜ *) | "\xE2\x89\x9D" (* ≔ | ≜ | ≝ *)
let map   = "|->" | "\xE2\x86\xA6" (* ↦ *)
let arrow = "->"  | "\xE2\x86\x92" (* → *)
let prod  = "*"   | "\xC3\x97" (* × *)

let subscript = '\xE2' '\x82' ['\x80'-'\x89']
let kan       = 'U' subscript*
let pre       = 'V' subscript*

let indempty = "ind-empty" | "ind\xE2\x82\x80" (* ind₀ *)
let indunit  = "ind-unit"  | "ind\xE2\x82\x81" (* ind₁ *)
let indbool  = "ind-bool"  | "ind\xE2\x82\x82" (* ind₂ *)



let iota2 = "\xCE\xB9\xE2\x82\x82" (* ι₂ *)

let fla        = "\xE2\x99\xAD" (* ♭ *)
let flaunit    = fla "-unit" (* ♭-unit *)
let flacounit  = fla "-counit" (* ♭-counit *)
let indfla     = "ind-" fla (* ind-♭ *)

let colon_flat  = ":_" fla (* :_♭ *)
let colon_sharp = ":_\xE2\x99\xAF" (* :_♯ *)
let colon_op    = ":_op"
let colon_id    = ":_id"
let dlt         = "<<" | "\xE2\x9F\xA8" (* ⟨ *)
let dgt         = ">>" | "\xE2\x9F\xA9" (* ⟩ *)

rule main = parse
| nl            { nextLine lexbuf; main lexbuf }
| inlineComment { nextLine lexbuf; main lexbuf }
| "{-"          { multiline lexbuf }
| "begin"       { ext "" lexbuf }
| ws+           { main lexbuf }
| kan as s      { KAN (getLevel s) } | pre as s      { PRE (getLevel s) }
| colon_flat    { COLON_FLAT }       | colon_sharp   { COLON_SHARP }
| colon_op      { COLON_OP }         | colon_id      { COLON_ID }
| dlt           { DLT }              | dgt           { DGT }
| ":"           { COLON }            | ","           { COMMA }
| "("           { LPARENS }          | ")"           { RPARENS }
| "["           { LSQ }              | "]"           { RSQ }
| "<"           { LT }               | ">"           { GT }
| "."           { DOT }              | "-"           { NEGATE }
| defeq         { DEFEQ }            | map           { MAP }
| arrow         { ARROW }            | prod          { PROD }
| fla           { FLA }              | flaunit       { FLAUNIT }
| flacounit     { FLACOUNIT }        | indfla        { INDFLA }
| eof           { EOF }
| ident as s    {
  match s with
  | "/\\"                    | "\xE2\x88\xA7"    -> AND       (* ∧ *)
  | "\\/"                    | "\xE2\x88\xA8"    -> OR        (* ∨ *)
  | "/\\d"                   | "\xE2\x88\xA7d"   -> DAND      (* ∧d *)
  | "\\/d"                   | "\xE2\x88\xA8d"   -> DOR       (* ∨d *)
  | "@@"                                         -> DAPP
  | "HomP"                                       -> HOMP
  | "op-mod"                                     -> OPMOD
  | "op-in"                                      -> OPIN
  | "op-elim"                                    -> OPELIM
  | "forall"                 | "\xCE\xA0" | "П"  -> PI        (* Π *)
  | "summa"                  | "\xCE\xA3"        -> SIGMA     (* Σ *)
  | "\\"                     | "\xCE\xBB"        -> LAM       (* λ *)
  | "ind-W"                  | "ind\xE1\xB5\x82" -> INDW      (* indᵂ *)
  | "module"     -> MODULE   | "where"           -> WHERE
  | "import"     -> IMPORT   | "option"          -> OPTION
  | "PathP"      -> PATHP    | "transp"          -> TRANSP
  | "_"          -> IRREF    | "@"               -> APPFORMULA
  | "plugin"     -> PLUGIN   | "?"               -> HOLE
  | "Partial"    -> PARTIAL  | "PartialP"        -> PARTIALP
  | "inc"        -> INC      | "ouc"             -> OUC
  | "hcomp"      -> HCOMP    | "Glue"            -> GLUE
  | "glue"       -> GLUEELEM | "unglue"          -> UNGLUE
  | "W"          -> W        | "sup"             -> SUP
  | "coequ"      -> COEQU    | "\xCE\xB9\xE2\x82\x82" -> IOTA2
  | "resp"       -> RESP     | "coequ-ind"       -> INDCOEQU
  | "hsDisc"     -> DISC     | "base"            -> BASE
  | "hub"        -> HUB      | "spoke"           -> SPOKE
  | "disc-ind"   -> INDDISC
  | "__nat"      -> NAT      | "__zero"          -> ZERO
  | "__succ"     -> SUCC     | "__ind_nat"       -> INDNAT
  | "\xE2\x99\xAD"                               -> FLA       (* ♭ *)
  | "\xE2\x99\xAD-unit"                          -> FLAUNIT   (* ♭-unit *)
  | "\xE2\x99\xAD-counit"                        -> FLACOUNIT (* ♭-counit *)
  | "ind-\xE2\x99\xAD"                           -> INDFLA    (* ind-♭ *)
  | "\xE2\x84\x91"                               -> IM        (* ℑ *)
  | "\xE2\x84\x91-unit"                          -> INF       (* ℑ-unit *)
  | "\xE2\x84\x91-join"                          -> JOIN      (* ℑ-join *)
  | "ind-\xE2\x84\x91"                           -> INDIM     (* ind-ℑ *)
  | "ind-empty"              | "ind\xE2\x82\x80" -> INDEMPTY
  | "ind-unit"               | "ind\xE2\x82\x81" -> INDUNIT
  | "ind-bool"               | "ind\xE2\x82\x82" -> INDBOOL
  | "definition"             | "def"
  | "theorem"                | "lemma"
  | "corollary"              | "proposition"     -> DEF
  | "axiom"                  | "postulate"       -> AXIOM
  | "Id"         -> ID       | "ref"             -> REF
  | "idJ"        -> IDJ      | _                 -> IDENT s
}

and multiline = parse
| "-}" { main lexbuf }
| nl   { nextLine lexbuf; multiline lexbuf }
| eof  { failwith "EOF in multiline comment" }
| _    { multiline lexbuf }

and ext buf = parse
| "end" { EXT buf }
| nl    { nextLine lexbuf; ext (buf ^ Lexing.lexeme lexbuf) lexbuf }
| eof   { failwith "unterminated external code" }
| _     { ext (buf ^ Lexing.lexeme lexbuf) lexbuf }
