import Init

/-!
# Closed mathematical alphabet

Only these constructors enter the mathematical layout. The model has no raw TeX or
HTML constructor. The notation for these symbols is shared by the checker and report.
-/

namespace SigabaNeo.Paper

inductive Symbol where
  | A | B | H | G | T | a | b | c | d | e | g | h | k | p | r | s | u | v | x | y | z | i | j
  | t | m | w | F | X | mu | rho | sbar | abar | half | ceilHalf | quarter | cm | em | dTwo | dOne | msg
  | res | bit | inputByte | pk | sk | mpk | msk | ct | skF | decode | msb | round | evalPK
  | evalCT | aut | digits | testBox | assemble | extend | row | short | target | trap | trapRow
  | publicKey | eb | ej | e0 | c0 | A0 | B2 | kF | yF | cF | AF | sJ | hJ | HJ | Ain | Aaut
  | cin | caut | ein | eaut | Caut | Cin | kappaF | beta | cmzero | zero | one | firstRow
  | ebot | cBot | seedSpace | secretSpace | maskSpace | etaLaw | hash | chiS | chiE | chiT
  | chiFl | ringLaw | bigBox | matrixHash | vAut | vHelp | parameterQ | parameterK | alpha | omega
  | security | two | twoTau | tau | mBar | mB | ell | hSet | dSet | kSet | posDig | autDig | raw | makeY | makeKappa
  | sigmaH | sigmaK
  | three | four | five | six | seven | eight | nine | kappa | eta | dimension | polyRing | quotient
  | addr | tableWidth | unit | exponent | ringDegree | positiveNat
  deriving Repr, DecidableEq, Inhabited

namespace Symbol

def all : List Symbol :=
  [.A, .B, .H, .G, .T, .a, .b, .c, .d, .e, .g, .h, .k, .p, .r, .s, .u, .v, .x, .y, .z, .i, .j,
  .t, .m, .w, .F, .X, .mu, .rho, .sbar, .abar, .half, .ceilHalf, .quarter, .cm, .em, .dTwo, .dOne, .msg,
  .res, .bit, .inputByte, .pk, .sk, .mpk, .msk, .ct, .skF, .decode, .msb, .round, .evalPK,
  .evalCT, .aut, .digits, .testBox, .assemble, .extend, .row, .short, .target, .trap, .trapRow,
  .publicKey, .eb, .ej, .e0, .c0, .A0, .B2, .kF, .yF, .cF, .AF, .sJ, .hJ, .HJ, .Ain, .Aaut,
  .cin, .caut, .ein, .eaut, .Caut, .Cin, .kappaF, .beta, .cmzero, .zero, .one, .firstRow,
  .ebot, .cBot, .seedSpace, .secretSpace, .maskSpace, .etaLaw, .hash, .chiS, .chiE, .chiT,
  .chiFl, .ringLaw, .bigBox, .matrixHash, .vAut, .vHelp, .parameterQ, .parameterK, .alpha, .omega,
  .security, .two, .twoTau, .tau, .mBar, .mB, .ell, .hSet, .dSet, .kSet, .posDig, .autDig, .raw, .makeY, .makeKappa,
  .sigmaH, .sigmaK,
  .three, .four, .five, .six, .seven, .eight, .nine, .kappa, .eta, .dimension, .polyRing, .quotient,
  .addr, .tableWidth, .unit, .exponent, .ringDegree, .positiveNat]

def numeral : Symbol → Bool
  | .zero | .one | .two | .three | .four | .five | .six | .seven | .eight | .nine => true
  | _ => false

end Symbol

inductive Unary where
  | neg | transpose | parens | fst | snd | firstRow | secondRow | uniform | clog | range
  deriving Repr, DecidableEq, Inhabited

namespace Unary

def all : List Unary :=
  [.neg, .transpose, .parens, .fst, .snd, .firstRow, .secondRow, .uniform, .clog, .range]

end Unary

inductive Binary where
  | add | sub | mul | dot | pair | app | index | power | sum | columns | rows | whenTrue
  | otherwise | equal | member | family | draw | comma | uniformDraw | assign | times | decimal
  deriving Repr, DecidableEq, Inhabited

namespace Binary

def all : List Binary :=
  [.add, .sub, .mul, .dot, .pair, .app, .index, .power, .sum, .columns, .rows, .whenTrue,
  .otherwise, .equal, .member, .family, .draw, .comma, .uniformDraw, .assign, .times, .decimal]

end Binary

/-- The presentation tree, after erasing types and the evaluation environment. -/
inductive Formula where
  | atom (sym : Symbol)
  | unary (op : Unary) (x : Formula)
  | binary (op : Binary) (x y : Formula)
  deriving Repr, DecidableEq, Inhabited

end SigabaNeo.Paper
