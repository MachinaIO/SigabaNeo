import Init

/-!
# Closed mathematical alphabet

No author-supplied TeX, identifiers or control sequences enter a formula. The paired glyphs
form the reviewed alphabet for the two backends. Operator names are TeX commands with fixed
arity. Their definitions are provided once by the layout library.
-/

namespace SigabaNeo.Paper

inductive Symbol where
  | A | B | H | G | T | a | b | c | d | e | g | h | k | p | r | s | u | v | x | y | z | i | j
  | t | m | w | F | X | mu | rho | sbar | abar | half | quarter | cm | em | dTwo | dOne | msg
  | res | bit | inputByte | pk | sk | mpk | msk | ct | skF | decode | msb | round | evalPK
  | evalCT | aut | digits | testBox | assemble | extend | row | short | target | trap | trapRow
  | publicKey | eb | ej | e0 | c0 | A0 | B2 | kF | yF | cF | AF | sJ | hJ | HJ | Ain | Aaut
  | cin | caut | ein | eaut | Caut | Cin | kappaF | beta | cmzero | zero | one | firstRow
  | ebot | cBot | seedSpace | secretSpace | maskSpace | etaLaw | hash | chiS | chiE | chiT
  | chiFl | ringLaw | bigBox | reply | vAut | vHelp | parameterQ | parameterK | alpha | omega
  | security | two | twoTau | tau | mBar | mB | ell | hSet | dSet | kSet | posDig | autDig | raw | makeY | makeKappa
  | sigmaH | sigmaK
  | three | four | five | six | seven | eight | nine | kappa | eta | dimension | polyRing | quotient
  | addr | tableWidth | unit | exponent | ringDegree | positiveNat
  deriving Repr, DecidableEq, Inhabited

namespace Symbol

def all : List Symbol :=
  [.A, .B, .H, .G, .T, .a, .b, .c, .d, .e, .g, .h, .k, .p, .r, .s, .u, .v, .x, .y, .z, .i, .j,
  .t, .m, .w, .F, .X, .mu, .rho, .sbar, .abar, .half, .quarter, .cm, .em, .dTwo, .dOne, .msg,
  .res, .bit, .inputByte, .pk, .sk, .mpk, .msk, .ct, .skF, .decode, .msb, .round, .evalPK,
  .evalCT, .aut, .digits, .testBox, .assemble, .extend, .row, .short, .target, .trap, .trapRow,
  .publicKey, .eb, .ej, .e0, .c0, .A0, .B2, .kF, .yF, .cF, .AF, .sJ, .hJ, .HJ, .Ain, .Aaut,
  .cin, .caut, .ein, .eaut, .Caut, .Cin, .kappaF, .beta, .cmzero, .zero, .one, .firstRow,
  .ebot, .cBot, .seedSpace, .secretSpace, .maskSpace, .etaLaw, .hash, .chiS, .chiE, .chiT,
  .chiFl, .ringLaw, .bigBox, .reply, .vAut, .vHelp, .parameterQ, .parameterK, .alpha, .omega,
  .security, .two, .twoTau, .tau, .mBar, .mB, .ell, .hSet, .dSet, .kSet, .posDig, .autDig, .raw, .makeY, .makeKappa,
  .sigmaH, .sigmaK,
  .three, .four, .five, .six, .seven, .eight, .nine, .kappa, .eta, .dimension, .polyRing, .quotient,
  .addr, .tableWidth, .unit, .exponent, .ringDegree, .positiveNat]

def glyph : Symbol → String × String
  | .A => ("\\mathbf{A}", "<mi mathvariant=\"bold\">A</mi>")
  | .B => ("\\mathbf{B}", "<mi mathvariant=\"bold\">B</mi>")
  | .H => ("\\mathbf{H}", "<mi mathvariant=\"bold\">H</mi>")
  | .G => ("\\mathbf{G}", "<mi mathvariant=\"bold\">G</mi>")
  | .T => ("\\mathbf{T}", "<mi mathvariant=\"bold\">T</mi>")
  | .a => ("\\mathbf{a}", "<mi mathvariant=\"bold\">a</mi>")
  | .b => ("\\mathbf{b}", "<mi mathvariant=\"bold\">b</mi>")
  | .c => ("\\mathbf{c}", "<mi mathvariant=\"bold\">c</mi>")
  | .d => ("\\mathbf{d}", "<mi mathvariant=\"bold\">d</mi>")
  | .e => ("\\mathbf{e}", "<mi mathvariant=\"bold\">e</mi>")
  | .g => ("\\mathbf{g}", "<mi mathvariant=\"bold\">g</mi>")
  | .h => ("\\mathbf{h}", "<mi mathvariant=\"bold\">h</mi>")
  | .k => ("k", "<mi>k</mi>")
  | .p => ("\\mathbf{p}", "<mi mathvariant=\"bold\">p</mi>")
  | .r => ("\\mathbf{r}", "<mi mathvariant=\"bold\">r</mi>")
  | .s => ("\\mathbf{s}", "<mi mathvariant=\"bold\">s</mi>")
  | .u => ("\\mathbf{u}", "<mi mathvariant=\"bold\">u</mi>")
  | .v => ("\\mathbf{v}", "<mi mathvariant=\"bold\">v</mi>")
  | .x => ("\\mathbf{x}", "<mi mathvariant=\"bold\">x</mi>")
  | .y => ("\\mathbf{y}", "<mi mathvariant=\"bold\">y</mi>")
  | .z => ("\\mathbf{z}", "<mi mathvariant=\"bold\">z</mi>")
  | .i => ("i", "<mi>i</mi>")
  | .j => ("j", "<mi>j</mi>")
  | .t => ("t", "<mi>t</mi>")
  | .m => ("m", "<mi>m</mi>")
  | .w => ("w", "<mi>w</mi>")
  | .F => ("F", "<mi>F</mi>")
  | .X => ("X", "<mi>X</mi>")
  | .mu => ("\\mu", "<mi>μ</mi>")
  | .rho => ("\\rho", "<mi>ρ</mi>")
  | .sbar => ("\\bar{s}", "<mover><mi>s</mi><mo>¯</mo></mover>")
  | .abar => ("\\bar{\\mathbf{a}}", "<mover><mi mathvariant=\"bold\">a</mi><mo>¯</mo></mover>")
  | .half => ("\\lceil{q/2}\\rceil", "<mrow><mo>⌈</mo><mi>q</mi><mo>/</mo><mn>2</mn><mo>⌉</mo></mrow>")
  | .quarter => ("q/4", "<mrow><mi>q</mi><mo>/</mo><mn>4</mn></mrow>")
  | .cm => ("c_m", "<msub><mi>c</mi><mi>m</mi></msub>")
  | .em => ("e_m", "<msub><mi>e</mi><mi>m</mi></msub>")
  | .dTwo => ("d_2", "<msub><mi>d</mi><mn>2</mn></msub>")
  | .dOne => ("d_1", "<mi>d₁</mi>")
  | .msg => ("\\mu'", "<mi>μ′</mi>")
  | .res => ("v", "<mi>v</mi>")
  | .bit => ("m'", "<mi>m′</mi>")
  | .inputByte => ("x_i", "<mi>xᵢ</mi>")
  | .pk => ("\\mathsf{pk}", "<mi mathvariant=\"sans-serif\">pk</mi>")
  | .sk => ("\\mathsf{sk}", "<mi mathvariant=\"sans-serif\">sk</mi>")
  | .mpk => ("\\mathsf{mpk}", "<mi mathvariant=\"sans-serif\">mpk</mi>")
  | .msk => ("\\mathsf{msk}", "<mi mathvariant=\"sans-serif\">msk</mi>")
  | .ct => ("\\mathsf{ct}", "<mi mathvariant=\"sans-serif\">ct</mi>")
  | .skF => ("\\mathsf{sk}_{F}", "<msub><mi mathvariant=\"sans-serif\">sk</mi><mi>F</mi></msub>")
  | .decode => ("\\mathsf{Decode}", "<mi mathvariant=\"sans-serif\">Decode</mi>")
  | .msb => ("\\mathsf{MSB}", "<mi mathvariant=\"sans-serif\">MSB</mi>")
  | .round => ("\\mathsf{Round}", "<mi mathvariant=\"sans-serif\">Round</mi>")
  | .evalPK => ("\\mathsf{EvalPK}", "<mi mathvariant=\"sans-serif\">EvalPK</mi>")
  | .evalCT => ("\\mathsf{EvalCT}", "<mi mathvariant=\"sans-serif\">EvalCT</mi>")
  | .aut => ("\\mathsf{Aut}", "<mi mathvariant=\"sans-serif\">Aut</mi>")
  | .digits => ("\\mathsf{Dig}", "<mi mathvariant=\"sans-serif\">Dig</mi>")
  | .testBox => ("\\mathcal{B}_{\\mathrm{sm}}", "<msub><mi>ℬ</mi><mi mathvariant=\"normal\">sm</mi></msub>")
  | .assemble => ("\\mathsf{Assemble}", "<mi mathvariant=\"sans-serif\">Assemble</mi>")
  | .extend => ("\\mathsf{Augment}", "<mi mathvariant=\"sans-serif\">Augment</mi>")
  | .row => ("\\mathsf{Unpack}", "<mi mathvariant=\"sans-serif\">Unpack</mi>")
  | .short => ("\\mathcal{P}_{F}", "<msub><mi>𝒫</mi><mi>F</mi></msub>")
  | .target => ("\\mathbf{y}_{\\star}", "<msub><mi mathvariant=\"bold\">y</mi><mo>⋆</mo></msub>")
  | .trap => ("\\mathcal{T}_{\\mathbf{T}}", "<msub><mi>𝒯</mi><mi mathvariant=\"bold\">T</mi></msub>")
  | .trapRow => ("\\mathsf{TrapRow}", "<mi mathvariant=\"sans-serif\">TrapRow</mi>")
  | .publicKey => ("\\mathsf{Public}", "<mi mathvariant=\"sans-serif\">Public</mi>")
  | .eb => ("\\mathbf{e}_{b}", "<msub><mi mathvariant=\"bold\">e</mi><mi>b</mi></msub>")
  | .ej => ("\\mathbf{e}_{j}", "<msub><mi mathvariant=\"bold\">e</mi><mi>j</mi></msub>")
  | .e0 => ("\\mathbf{e}_{0}", "<msub><mi mathvariant=\"bold\">e</mi><mi>0</mi></msub>")
  | .c0 => ("\\mathbf{c}_{0}", "<msub><mi mathvariant=\"bold\">c</mi><mi>0</mi></msub>")
  | .A0 => ("\\mathbf{A}_{0}", "<msub><mi mathvariant=\"bold\">A</mi><mi>0</mi></msub>")
  | .B2 => ("\\mathbf{B}^{(2)}", "<msup><mi mathvariant=\"bold\">B</mi><mrow><mo>(</mo><mn>2</mn><mo>)</mo></mrow></msup>")
  | .kF => ("\\mathbf{k}_{F}", "<msub><mi mathvariant=\"bold\">k</mi><mi>F</mi></msub>")
  | .yF => ("\\mathbf{y}_{F}", "<msub><mi mathvariant=\"bold\">y</mi><mi>F</mi></msub>")
  | .cF => ("\\mathbf{c}_{F}", "<msub><mi mathvariant=\"bold\">c</mi><mi>F</mi></msub>")
  | .AF => ("\\mathbf{A}_{F}", "<msub><mi mathvariant=\"bold\">A</mi><mi>F</mi></msub>")
  | .sJ => ("\\mathbf{s}_{j}", "<msub><mi mathvariant=\"bold\">s</mi><mi>j</mi></msub>")
  | .hJ => ("\\mathbf{h}_{j}", "<msub><mi mathvariant=\"bold\">h</mi><mi>j</mi></msub>")
  | .HJ => ("\\mathbf{H}_{j}", "<msub><mi mathvariant=\"bold\">H</mi><mi>j</mi></msub>")
  | .Ain => ("\\mathbf{A}^{\\mathsf{in}}", "<msup><mi mathvariant=\"bold\">A</mi><mi>in</mi></msup>")
  | .Aaut => ("\\mathbf{A}^{\\mathsf{aut}}", "<msup><mi mathvariant=\"bold\">A</mi><mi>aut</mi></msup>")
  | .cin => ("\\mathbf{c}^{\\mathsf{in}}", "<msup><mi mathvariant=\"bold\">c</mi><mi>in</mi></msup>")
  | .caut => ("\\mathbf{c}^{\\mathsf{aut}}", "<msup><mi mathvariant=\"bold\">c</mi><mi>aut</mi></msup>")
  | .ein => ("\\mathbf{e}^{\\mathsf{in}}", "<msup><mi mathvariant=\"bold\">e</mi><mi>in</mi></msup>")
  | .eaut => ("\\mathbf{e}^{\\mathsf{aut}}", "<msup><mi mathvariant=\"bold\">e</mi><mi>aut</mi></msup>")
  | .Caut => ("\\mathbf{C}^{\\mathsf{aut}}", "<msup><mi mathvariant=\"bold\">C</mi><mi>aut</mi></msup>")
  | .Cin => ("\\mathbf{C}^{\\mathsf{in}}", "<msup><mi mathvariant=\"bold\">C</mi><mi>in</mi></msup>")
  | .kappaF => ("\\boldsymbol{\\kappa}_F", "<msub><mi mathvariant=\"bold\">κ</mi><mi>F</mi></msub>")
  | .beta => ("\\boldsymbol{\\beta}", "<mi>β</mi>")
  | .cmzero => ("\\mathbf{0}", "<mn mathvariant=\"bold\">0</mn>")
  | .zero => ("0", "<mn>0</mn>")
  | .one => ("1", "<mn>1</mn>")
  | .firstRow => ("\\mathbf{B}^{(1)}", "<msup><mi mathvariant=\"bold\">B</mi><mn>(1)</mn></msup>")
  | .ebot => ("\\mathbf{e}^{\\bot}", "<msup><mi mathvariant=\"bold\">e</mi><mo>⊥</mo></msup>")
  | .cBot => ("\\mathbf{c}^{\\bot}", "<msup><mi mathvariant=\"bold\">c</mi><mo>⊥</mo></msup>")

  | .seedSpace => ("\\{0,1\\}^{\\kappa}", "<msup><mrow><mo>{</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo>}</mo></mrow><mi>κ</mi></msup>")
  | .secretSpace => ("\\mathbb{Z}_{q}^{d}", "<msubsup><mi>ℤ</mi><mi>q</mi><mi>d</mi></msubsup>")
  | .maskSpace => ("\\{0,1\\}^{m}", "<msup><mrow><mo>{</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo>}</mo></mrow><mi>m</mi></msup>")
  | .etaLaw => ("\\chi_{\\eta}", "<msub><mi>χ</mi><mi>η</mi></msub>")
  | .hash => ("\\mathcal{O}_{0}", "<msub><mi>𝒪</mi><mn>0</mn></msub>")
  | .chiS => ("\\chi_{s}", "<msub><mi>χ</mi><mi>s</mi></msub>")
  | .chiE => ("\\chi_{e}", "<msub><mi>χ</mi><mi>e</mi></msub>")
  | .chiT => ("\\chi_{T}", "<msub><mi>χ</mi><mi>T</mi></msub>")
  | .chiFl => ("\\chi_{\\mathsf{fl}}", "<msub><mi>χ</mi><mi>fl</mi></msub>")
  | .ringLaw => ("\\mathcal{R}_{K,q}", "<msub><mi>ℛ</mi><mrow><mi>K</mi><mo>,</mo><mi>q</mi></mrow></msub>")
  | .bigBox => ("\\mathcal{B}_{\\mathrm{lg}}", "<msub><mi>ℬ</mi><mi mathvariant=\"normal\">lg</mi></msub>")
  | .reply => ("\\omega_{A}", "<msub><mi>ω</mi><mi>A</mi></msub>")
  | .vAut => ("\\mathbf{s}^{\\mathsf{aut}}", "<msup><mi mathvariant=\"bold\">s</mi><mi>aut</mi></msup>")
  | .vHelp => ("\\mathbf{s}^{\\mathsf{h}}", "<msup><mi mathvariant=\"bold\">s</mi><mi>h</mi></msup>")
  | .parameterQ => ("q", "<mi>q</mi>")
  | .parameterK => ("K", "<mi>K</mi>")
  | .alpha => ("\\alpha", "<mi>α</mi>")
  | .omega => ("\\omega", "<mi>ω</mi>")
  | .security => ("1^{\\kappa}", "<msup><mn>1</mn><mi>κ</mi></msup>")
  | .two => ("2", "<mn>2</mn>")
  | .twoTau => ("2\\tau", "<mrow><mn>2</mn><mi>τ</mi></mrow>")
  | .tau => ("\\tau", "<mi>τ</mi>")
  | .mBar => ("\\bar{m}", "<mover><mi>m</mi><mo>¯</mo></mover>")
  | .mB => ("m_B", "<msub><mi>m</mi><mi>B</mi></msub>")
  | .ell => ("\\ell", "<mi>ℓ</mi>")
  | .hSet => ("\\mathcal{J}", "<mi>𝒥</mi>")
  | .dSet => ("\\mathcal{D}", "<mi>𝒟</mi>")
  | .kSet => ("\\mathcal{K}", "<mi>𝒦</mi>")
  | .posDig => ("[\\ell]\\times\\mathcal{D}", "<mrow><mo>[</mo><mi>ℓ</mi><mo>]</mo><mo>×</mo><mi>𝒟</mi></mrow>")
  | .autDig => ("\\mathcal{K}\\times\\mathcal{D}", "<mrow><mi>𝒦</mi><mo>×</mo><mi>𝒟</mi></mrow>")
  | .raw => ("\\widetilde{m}", "<mover><mi>m</mi><mo>~</mo></mover>")
  | .makeY => ("\\mathsf{Row}", "<mi mathvariant=\"sans-serif\">Row</mi>")
  | .makeKappa => ("\\mathsf{Const}", "<mi mathvariant=\"sans-serif\">Const</mi>")
  | .sigmaH => ("\\sigma^{\\mathsf{h}}", "<msup><mi>σ</mi><mi mathvariant=\"sans-serif\">h</mi></msup>")
  | .sigmaK => ("\\sigma^{\\mathsf{aut}}", "<msup><mi>σ</mi><mi mathvariant=\"sans-serif\">aut</mi></msup>")
  | .three => ("3", "<mn>3</mn>")
  | .four => ("4", "<mn>4</mn>")
  | .five => ("5", "<mn>5</mn>")
  | .six => ("6", "<mn>6</mn>")
  | .seven => ("7", "<mn>7</mn>")
  | .eight => ("8", "<mn>8</mn>")
  | .nine => ("9", "<mn>9</mn>")
  | .kappa => ("\\kappa", "<mi>κ</mi>")
  | .eta => ("\\eta", "<mi>η</mi>")
  | .dimension => ("d", "<mi>d</mi>")
  | .polyRing => ("R_q", "<msub><mi>R</mi><mi>q</mi></msub>")
  | .quotient => ("\\mathbb{Z}_q[X]/(X^N+1)",
      "<mrow><msub><mi>ℤ</mi><mi>q</mi></msub><mo>[</mo><mi>X</mi><mo>]</mo><mo>/</mo><mo>(</mo><msup><mi>X</mi><mi>N</mi></msup><mo>+</mo><mn>1</mn><mo>)</mo></mrow>")
  | .addr => ("b", "<mi>b</mi>")
  | .tableWidth => ("W", "<mi>W</mi>")
  | .unit => ("u", "<mi>u</mi>")
  | .exponent => ("e", "<mi>e</mi>")
  | .ringDegree => ("N", "<mi>N</mi>")
  | .positiveNat => ("\\mathbb{Z}_{>0}", "<msub><mi>ℤ</mi><mrow><mo>&gt;</mo><mn>0</mn></mrow></msub>")

def numeral : Symbol → Bool
  | .zero | .one | .two | .three | .four | .five | .six | .seven | .eight | .nine => true
  | _ => false

def token (sym : Symbol) : String := sym.glyph.1

end Symbol

inductive Unary where
  | neg | transpose | parens | fst | snd | firstRow | secondRow | uniform | clog | range
  deriving Repr, DecidableEq, Inhabited

namespace Unary

def all : List Unary :=
  [.neg, .transpose, .parens, .fst, .snd, .firstRow, .secondRow, .uniform, .clog, .range]

def token : Unary → String
  | .neg => "\\SNneg"
  | .transpose => "\\SNtrans"
  | .parens => "\\SNparen"
  | .fst => "\\SNfirst"
  | .snd => "\\SNsecond"
  | .firstRow => "\\SNtop"
  | .secondRow => "\\SNbottom"
  | .uniform => "\\SNuniform"
  | .clog => "\\SNclog"
  | .range => "\\SNrange"

end Unary

inductive Binary where
  | add | sub | mul | dot | pair | app | index | power | sum | columns | rows | whenTrue
  | otherwise | equal | member | family | draw | comma | uniformDraw | assign | times | decimal
  deriving Repr, DecidableEq, Inhabited

namespace Binary

def all : List Binary :=
  [.add, .sub, .mul, .dot, .pair, .app, .index, .power, .sum, .columns, .rows, .whenTrue,
  .otherwise, .equal, .member, .family, .draw, .comma, .uniformDraw, .assign, .times, .decimal]

def token : Binary → String
  | .add => "\\SNadd"
  | .sub => "\\SNsub"
  | .mul => "\\SNmul"
  | .dot => "\\SNdot"
  | .pair => "\\SNpair"
  | .app => "\\SNapply"
  | .index => "\\SNindex"
  | .power => "\\SNpower"
  | .sum => "\\SNsum"
  | .columns => "\\SNcols"
  | .rows => "\\SNrows"
  | .whenTrue => "\\SNwhen"
  | .otherwise => "\\SNelse"
  | .equal => "\\SNeq"
  | .member => "\\SNin"
  | .family => "\\SNfamily"
  | .draw => "\\SNdraw"
  | .comma => "\\SNcomma"
  | .uniformDraw => "\\SNsample"
  | .assign => "\\SNassign"
  | .times => "\\SNtimes"
  | .decimal => "\\SNdigits"

end Binary


/-- The presentation tree, after erasing types and the evaluation environment. -/
inductive Formula where
  | atom (sym : Symbol)
  | unary (op : Unary) (x : Formula)
  | binary (op : Binary) (x y : Formula)
  deriving Repr, DecidableEq, Inhabited

end SigabaNeo.Paper
