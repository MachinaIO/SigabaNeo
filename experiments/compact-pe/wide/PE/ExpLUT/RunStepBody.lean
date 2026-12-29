import PE.ExpLUT.RunStepSafe

/-!
# The bodies of `dec` and `keyGen`

The algorithms `dec` and `keyGen` of `explutCircuit S` with their subcircuits expanded, cut into three
parts each: the parsing of the input (`decHead`, `keyHead`, ending with the validity bit `vok`),
the computation (`decMid`, `keyMid`), and the masking of the output by `vok` (`decEnd`, `keyEnd`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit

/-- Accumulate one dot product in place, using only the first ring of Ak for products. -/
noncomputable def dotRow (cols : Size) (x y : Ref) (z : String) : Node :=
  let d : Ref := ⟨z, ⟨0, [("row", "N")]⟩⟩
  let tmp : Ref := ⟨"Ak", ⟨0, []⟩⟩
  .seq [
    .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [d,d] [d],
    .loop "col" cols (.seq [
      .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"]
        [x, y] [tmp],
      .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [d,tmp] [d]])]

noncomputable def tensorRow (x : Ref) (z : String) : Node :=
  dotRow "G4" x ⟨"VA", ⟨0, [("col", "N")]⟩⟩ z

/-- The transposed inverse has one contiguous row for each ciphertext output. -/
noncomputable def ctRows (x : String) (y : Ref) (z : String) : Node :=
  .loop "row" "C2" (dotRow "C2" ⟨x, ⟨0, [("row", .mul "C2" "N"), ("col", "N")]⟩⟩ y z)

noncomputable def tensorRows (rows : Size) (x : Ref) (z : String) : Node :=
  .loop "row" rows (tensorRow x z)

namespace ShortRow

/-- The word `cj` of the ring that `r` addresses. -/
def wordAt (r : Ref) (v : String) : Ref := ⟨r.buf, ⟨r.idx.base, r.idx.terms ++ [(v, 1)]⟩⟩
def loRef : Ref := ⟨"Ak", ⟨0, [("zi", 1)]⟩⟩
def hiRef : Ref := ⟨"Ak", ⟨"N", [("zi", 1)]⟩⟩
def slotRef : Ref := ⟨"Ak", ⟨.mul 2 "N", []⟩⟩
def bucketRef : Ref := ⟨"Ak", ⟨0, [("ci", 1), ("cj", 1)]⟩⟩
def digitRef : Ref := ⟨"VA", ⟨0, [("col", "N"), ("ci", 1)]⟩⟩
def outRef (z : String) : Ref := ⟨z, ⟨0, [("row", "N"), ("zi", 1)]⟩⟩

/-- Zero the `2N` buckets `Ak[0, 2N)`. -/
noncomputable def clear : Node :=
  .loop "zi" (.mul 2 "N") (.call ⟨WordSub, WordSub.tm⟩ ["K"] [loRef, loRef] [loRef])
/-- One coefficient product of a digit (short) and a word, added to bucket `ci + cj`. -/
noncomputable def cell (x : Ref) : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"] [digitRef, wordAt x "cj"] [slotRef],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [bucketRef, slotRef] [bucketRef]]
/-- The ordinary convolutions of all `G4` products of a row, summed in the buckets. -/
noncomputable def grid (x : Ref) : Node := .loop "col" "G4" (.loop "ci" "N" (.loop "cj" "N" (cell x)))
/-- Reduce modulo `X^N + 1` into ring `row` of `z`. -/
noncomputable def fold (z : String) : Node :=
  .loop "zi" "N" (.call ⟨WordSub, WordSub.tm⟩ ["K"] [loRef, hiRef] [outRef z])
/-- One output ring: `z_row = Σ_col x_{row,col} VA_col`, the digit ring `VA_col` short. -/
noncomputable def row (x : Ref) (z : String) : Node := .seq [clear, grid x, fold z]

@[simp] theorem wordAt_buf (r : Ref) (v : String) : (wordAt r v).buf = r.buf := rfl
@[simp] theorem loRef_buf : loRef.buf = "Ak" := rfl
@[simp] theorem hiRef_buf : hiRef.buf = "Ak" := rfl
@[simp] theorem slotRef_buf : slotRef.buf = "Ak" := rfl
@[simp] theorem bucketRef_buf : bucketRef.buf = "Ak" := rfl
@[simp] theorem digitRef_buf : digitRef.buf = "VA" := rfl
@[simp] theorem outRef_buf (z : String) : (outRef z).buf = z := rfl

end ShortRow

/-- `tensorRows` with the short digit factor `VA`: per coefficient `ShortMul`/`WordAdd`. -/
noncomputable def shortRows (rows : Size) (x : Ref) (z : String) : Node :=
  .loop "row" rows (ShortRow.row x z)

/-- Accumulate one output at its final location. Only Ak[0:N] is scratch. -/
noncomputable def pkCell (x y z : String) (xb zb : Size) : Node :=
  let d : Ref := ⟨z, ⟨zb, [("row", .mul "C2" "N"), ("k","N")]⟩⟩
  let tmp : Ref := ⟨"Ak", ⟨0, []⟩⟩
  .seq [
    .call ⟨RSub, RSub.tm⟩ [1,"N","K"] [d,d] [d],
    .loop "col" "C2" (.seq [
      .call ⟨VecMat, VecMat.tm⟩ [1,1,"N","K"]
        [⟨x, ⟨xb, [("row", .mul "C2" "N"), ("col","N")]⟩⟩,
         ⟨y, ⟨0, [("k", .mul "C2" "N"), ("col","N")]⟩⟩] [tmp],
      .call ⟨RAdd, RAdd.tm⟩ [1,"N","K"] [d,tmp] [d]])]

noncomputable def pkRows (x y z : String) (xb zb : Size) : Node :=
  .loop "row" 2 (.loop "k" "C2" (pkCell x y z xb zb))

namespace ShortDot

/-! ### Products with a short factor, with word operations

`shortProd x y` (`sdClear`, `sdGrid`, `sdFold`) computes `x · y` for a short ring `y` (centred
coefficients of size at most `16`) in `Ak[0, N)`, with `ShortMul`/`WordAdd`/`WordSub` only, using
`Ak[N, 3N]` as scratch. `dotRowS`/`tensorRowsS` are `dotRow`/`tensorRows` with these products
(`PE.ExpLUT.RunShortDot`). -/

/-- A reference into the scratch buffer `Ak`. -/
def akR (b : Size) (ts : List (String × Size)) : Ref := ⟨"Ak", ⟨b, ts⟩⟩

/-- Add a loop counter to a reference. -/
def plusV (r : Ref) (v : String) : Ref := ⟨r.buf, ⟨r.idx.base, r.idx.terms ++ [(v, 1)]⟩⟩

/-- Clear the `2N` convolution words `Ak[N, 3N)`. -/
noncomputable def sdClear : Node := .loop "zi" (.mul 2 "N")
  (.call ⟨WordSub, WordSub.tm⟩ ["K"] [akR "N" [("zi", 1)], akR "N" [("zi", 1)]] [akR "N" [("zi", 1)]])

/-- One product of a short coefficient of `y` with a coefficient of `x`, into its bucket. -/
noncomputable def sdCell (x y : Ref) : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"] [plusV y "ci", plusV x "cj"] [akR (.mul 3 "N") []],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [akR "N" [("ci", 1), ("cj", 1)], akR (.mul 3 "N") []]
    [akR "N" [("ci", 1), ("cj", 1)]]]

/-- The ordinary convolution of the short ring `y` with the ring `x`. -/
noncomputable def sdGrid (x y : Ref) : Node := .loop "ci" "N" (.loop "cj" "N" (sdCell x y))

/-- Reduction modulo `X^N + 1` into `Ak[0, N)`. -/
noncomputable def sdFold : Node := .loop "zi" "N"
  (.call ⟨WordSub, WordSub.tm⟩ ["K"] [akR "N" [("zi", 1)], akR (.mul 2 "N") [("zi", 1)]]
    [akR 0 [("zi", 1)]])

/-- **The short product** `Ak[0, N) = x · y` for a short ring `y`, with word operations only. -/
noncomputable def shortProd (x y : Ref) : Node := .seq [sdClear, sdGrid x y, sdFold]

/-- `dotRow` with the product `x · y` (short `y`) computed by `shortProd` in `Ak[0, N)`. -/
noncomputable def dotRowS (cols : Size) (x y : Ref) (z : String) : Node :=
  let d : Ref := ⟨z, ⟨0, [("row", "N")]⟩⟩
  let tmp : Ref := ⟨"Ak", ⟨0, []⟩⟩
  .seq [
    .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [d, d] [d],
    .loop "col" cols (.seq [sdClear, sdGrid x y, sdFold,
      .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [d, tmp] [d]])]

noncomputable def tensorRowS (x : Ref) (z : String) : Node :=
  dotRowS "G4" x ⟨"VA", ⟨0, [("col", "N")]⟩⟩ z

noncomputable def tensorRowsS (rows : Size) (x : Ref) (z : String) : Node :=
  .loop "row" rows (tensorRowS x z)

end ShortDot

namespace KGC2
noncomputable section
def rowRef : Ref := {buf := "sB", idx := {terms := [("j","N")]}}
def tmpRef : Ref := {buf := "sB", idx := {base := .mul "mb" "N"}}
def flatRef (b r : String) : Ref :=
  {buf := b, idx := {terms := [(r,.mul "K" "N"), ("k","N")]}}

/-! The trapdoor shift with word operations only (KeyGen sites 50/51): rings are kept as `N`
words of `sB`; `σ_{g^i}` is `i` rounds of a scatter/fold `σ_g` (`g = 1 + 2 N/W`) and the product
with the short digits `z` is a short schoolbook product (`ShortMul`, `WordAdd`). -/
namespace Words

/-- An index plus the word variable `zi`. -/
def plusZ (i : Index) : Index := ⟨i.base, i.terms ++ [("zi", 1)]⟩

/-- `n` word operations `b[io + zi] ← F(b[i0 + zi], b[i1 + zi])` in one buffer. -/
def zipW (o : Short.Op) (imp : Impl (Short.component o)) (b : String) (i0 i1 io : Index) (n : Size) :
    Node :=
  .loop "zi" n (.call ⟨Short.component o, imp⟩ ["K"] [⟨b, plusZ i0⟩, ⟨b, plusZ i1⟩] [⟨b, plusZ io⟩])

/-! ### The nodes of one term -/

def iM : Index := ⟨.mul "mb" "N", []⟩
def iM1 : Index := ⟨.mul (.add "mb" 1) "N", []⟩
def iM2 : Index := ⟨.mul (.add "mb" 2) "N", []⟩
def iM3 : Index := ⟨.mul (.add "mb" 3) "N", []⟩
def iJ : Index := ⟨0, [("j", "N")]⟩

/-- Zero the three scratch rings `M, M + 1, M + 2` of `sB`. -/
def clear3 : Node := zipW .minus WordSub.tm "sB" iM iM iM (.mul 3 "N")
/-- Ring `M` becomes ring `M` minus ring `M + 1`. -/
def fold1 : Node := zipW .minus WordSub.tm "sB" iM iM1 iM "N"
/-- Ring `M + 3` becomes ring `M` plus ring `M + 2`. -/
def fold2 : Node := zipW .plus WordAdd.tm "sB" iM iM2 iM3 "N"
/-- Ring `j` gets ring `M` added. -/
def accJ : Node := zipW .plus WordAdd.tm "sB" iJ iM iJ "N"

def sIdx : Index := ⟨.mul "mb" "N", [("h", "W"), ("r", .add 1 (.mul 2 "NW"))]⟩
def aIdx : Index := ⟨.mul (.add "mb" 3) "N", [("h", "W"), ("r", 1)]⟩

/-- Accumulate coefficient `h W + r` of ring `M + 3` at scratch position `h W + r (1 + 2 N/W)`. -/
def scCell : Node :=
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨"sB", sIdx⟩, ⟨"sB", aIdx⟩] [⟨"sB", sIdx⟩]
def scatW : Node := .loop "r" "W" (.loop "h" "NW" scCell)

/-- One `σ_g` of ring `M + 3`, `g = 1 + 2 N/W`. -/
def roundW : Node := .seq [clear3, scatW, fold1, fold2]

def zIdx : Index := ⟨0, [("i", .mul "K" "N"), ("k", "N"), ("ci", 1)]⟩
def yIdx : Index := ⟨.mul (.add "mb" 3) "N", [("cj", 1)]⟩
def cIdx : Index := ⟨.mul "mb" "N", [("ci", 1), ("cj", 1)]⟩

/-- One cell of the short schoolbook product `z_{i K + k} · sB[M + 3]` into rings `M, M + 1`. -/
def gCell : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"] [⟨"zk", zIdx⟩, ⟨"sB", yIdx⟩] [⟨"sB", iM2⟩],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨"sB", cIdx⟩, ⟨"sB", iM2⟩] [⟨"sB", cIdx⟩]]

def gridW : Node := .loop "ci" "N" (.loop "cj" "N" gCell)

/-- Copy the trapdoor ring `T_{j K + k}` to ring `M + 3` of `sB`. -/
def copyA : Node := .copy ⟨"sB", iM3⟩ (flatRef "tr" "j") "N"

/-- **One term of the trapdoor shift**, `sB[j] += σ_{g^i}(T_{j K + k}) · z_{i K + k}`, with word
operations only: copy, `i` rounds of `σ_g`, a short schoolbook product, a fold. -/
def trapTermW : Node := .seq [copyA, .loop "it" "i" roundW, clear3, gridW, fold1, accJ]

/-- One row of the trapdoor shift: clear `sB[j]`, then the `K` terms. -/
def trapRowW : Node := .seq [
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [rowRef, rowRef] [rowRef],
  .loop "k" "K" trapTermW]

/-- `sB[j] = Σ_k σ_{g^i}(T_{j K + k}) z_{i K + k}` for every `j < m̄`. -/
def applyTrapW : Node := .loop "j" "mb" trapRowW

end Words

/-- One term of the trapdoor shift (`Words.trapTermW`). -/
def trapTerm : Node := Words.trapTermW
/-- One row of the trapdoor shift (`Words.trapRowW`). -/
def trapRow : Node := Words.trapRowW
/-- The trapdoor shift (`Words.applyTrapW`). -/
def applyTrap : Node := Words.applyTrapW
/-- The ring `key[(i BC + j) N]`. -/
def keyRowRef : Ref := { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("j", "N")] } }
/-- One ring of the shift: `key[(i BC + j) N] += sB[j N]`. -/
def addRow : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [keyRowRef, { buf := "sB", idx := { base := 0, terms := [("j", "N")] } }] [keyRowRef]
/-- The shift of the short coordinates of block `i`, one ring per call. -/
def addRows : Node := .loop "j" "mb" addRow
/-- The box test of one ring of block `i`, folded into `bok`. -/
def boxRow : Node := .seq [
  .call ⟨InBox, InBox.tm⟩ [1, "N", "K", "bxB", "shB"] [keyRowRef] [{ buf := "tok", idx := { base := 0, terms := [] } }],
  .select { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]
/-- The box test of the short coordinates of block `i`, one ring per call. -/
def boxRows : Node := .loop "j" "mb" boxRow

end
end KGC2

/-- The parsing of the input of `dec`. -/
noncomputable def decHead : List Node := [
  .call ⟨ReadFrame, ReadFrame.tm⟩ ["Lsk"] [⟨"din", ⟨.add (.mul 2 "Lg") 1, []⟩⟩]
    [{buf := "fok"}, {buf := "wS"}],
  .call ⟨Pack, Pack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .copy ⟨"din", ⟨.add (.mul 2 (.mul "W" "b")) 1, []⟩⟩
    ⟨"din", ⟨.add (.add (.mul 2 "Lg") (.mul 2 "Lsk")) 2, []⟩⟩
    (.add (.add (.mul 2 "Lt") 1) (.add (.mul 2 "Lct") 1)),
  .call ⟨Frame, Frame.tm⟩ [.mul "W" "b"] [{buf := "din"}] [{buf := "din"}],
  .call ⟨Const, Const.tm⟩ ["Wl", .add (.mul 2 "Lt") 2] [] [{buf := "flen"}],
  .call ⟨Field, Field.tm⟩ [.add (.mul 2 "Lt") 2, "Wl", 2, 1, "Lt", 0]
    [{buf := "din"}, {buf := "flen"}] [{buf := "wT"}, {buf := "flen"}, {buf := "tok"}],
  .call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "tab", idx := { base := 0, terms := [] } }, { buf := "mode", idx := { base := 0, terms := [] } }],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } },
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } },
  .call ⟨ReadFrame, ReadFrame.tm⟩ ["Lct"] [⟨"din", ⟨.add (.mul 2 "Lt") 2, []⟩⟩]
    [{buf := "tok"}, {buf := "wC"}],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]

/-- Add one coordinate of the transformed B block to the running decryption sum.
The single product overwrites the entire scratch ring before the add reads it. -/
noncomputable def decDotBody : Node :=
  .seq [
    .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"]
      [{ buf := "sB", idx := { base := 0, terms := [("j", "N")] } },
       { buf := "key", idx := { base := 0, terms := [("i", .mul "BC" "N"), ("j", "N")] } }]
      [{ buf := "r1", idx := { base := 0, terms := [] } }],
    .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"]
      [{ buf := "acc", idx := { base := 0, terms := [] } },
       { buf := "r1", idx := { base := 0, terms := [] } }]
      [{ buf := "acc", idx := { base := 0, terms := [] } }]]

/-- The computation of `dec`, up to the decoded bit `mu`. -/
noncomputable def decMid : List Node := [
  .call ⟨Pack, Pack.tm⟩ [(.mul "Cc" "N"), "K"] [{ buf := "wC", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := 0, terms := [] } }],
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "g1", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } } (.mul "C2" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      shortRows "M4" ⟨"mpk", ⟨(.mul (.add "oAin" (.mul "i" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Ar",
      .copy { buf := "Cm", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul (.add "oa" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      .copy { buf := "Cm", idx := { base := (.mul "C2" "N"), terms := [] } } { buf := "ct", idx := { base := (.mul (.add "ccb" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      shortRows "C2" ⟨"ct", ⟨(.mul (.add "cci" (.mul "i" "CD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "x2",
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Cm", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
      ctRows "VC" ⟨"ccur", ⟨0, [("col", "N")]⟩⟩ "x3",
      .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := 0, terms := [] } }],
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .seq [
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
              shortRows "M4" ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Mid",
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
              pkRows "mpk" "VM" "Ar" (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N") (.mul (.mul (.add (.pow2 "t") "j") "M4") "N")],
            .seq [
              ctRows "VM" ⟨"ct", ⟨(.mul (.add "ch" (.mul (.mul 2 "t") "C2")) "N"), [("col", "N")]⟩⟩ "x1",
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.add (.mul 2 "t") 1) "M4")) "N"), terms := [] } }] [{ buf := "Gc", idx := { base := 0, terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.add (.mul 2 "t") 1) "C2")) "N"), terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
              .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
              shortRows "C2" ⟨"ct", ⟨(.mul (.add "cca" (.mul "t" "CD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "x2",
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
              ctRows "VC" ⟨"ck", ⟨0, [("col", "N")]⟩⟩ "x3",
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "x2", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "C2") "N"), terms := [] } }]]])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "C2" "N"),
      .loop "j" "W" (
        .seq [
          .seq [
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
            pkRows "Ar" "VG" "tA" (.mul (.mul "j" "M4") "N") 0,
            .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]],
          .seq [
            ctRows "VG" ⟨"cr", ⟨(.mul (.mul "j" "C2") "N"), [("col", "N")]⟩⟩ "x1",
            .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "ccur", idx := { base := 0, terms := [] } }]]])]),
  .loop "i" "W" (
    .seq [
      .loop "k" "BC" (.call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "ct", idx := { base := 0, terms := [("k", "N")] } }, { buf := "mpk", idx := { base := (.mul "BC" "N"), terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]),
      .loop "k" "BC" (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]),
      .loop "j" "BC" decDotBody,
      .loop "k" "J2" (
        .seq [
          .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("k", (.mul "C2" "N"))] } }, { buf := "mpk", idx := { base := (.mul (.add "oH" "C2") "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "g1", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }]])]),
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "Acur", idx := { base := (.mul "C2" "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }, { buf := "mpk", idx := { base := (.mul (.add "od" 1) "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "acc", idx := { base := 0, terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨Decode, Decode.tm⟩ ["N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "mu", idx := { base := 0, terms := [] } }]]

/-- The masking and framing of the bit of `dec`. -/
noncomputable def decEnd : List Node := [
  .call ⟨Mask, Mask.tm⟩ [1, 1] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "mu", idx := { base := 0, terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ [1] [{ buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "dout", idx := { base := 0, terms := [] } }]]

/-- The parsing of the input of `keyGen`. -/
noncomputable def keyHead : List Node := [
  .call ⟨ReadFrame, ReadFrame.tm⟩ ["Lmsk"] [⟨"kin", ⟨.add (.mul 2 "Lg") 1, []⟩⟩]
    [{buf := "fok"}, {buf := "wM"}],
  .call ⟨Pack, Pack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "wM", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "Tn" "N"), "K"] [{ buf := "wM", idx := { base := "Lmpk", terms := [] } }] [{ buf := "tr", idx := { base := 0, terms := [] } }],
  .copy ⟨"kin", ⟨.add (.mul 2 (.mul "W" "b")) 1, []⟩⟩
    ⟨"kin", ⟨.add (.add (.mul 2 "Lg") (.mul 2 "Lmsk")) 2, []⟩⟩
    (.add (.mul 2 "Lt") 1),
  .call ⟨Frame, Frame.tm⟩ [.mul "W" "b"] [{buf := "kin"}] [{buf := "kin"}],
  .call ⟨Const, Const.tm⟩ ["Wl", .add (.mul 2 "Lt") 2] [] [{buf := "flen"}],
  .call ⟨Field, Field.tm⟩ [.add (.mul 2 "Lt") 2, "Wl", 2, 1, "Lt", 0]
    [{buf := "kin"}, {buf := "flen"}] [{buf := "wT"}, {buf := "flen"}, {buf := "tok"}],
  .call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "tab", idx := { base := 0, terms := [] } }, { buf := "mode", idx := { base := 0, terms := [] } }],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } },
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]

/-- The computation of `keyGen`, up to the framed key `kout`. -/
noncomputable def keyMid : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "g0", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      ShortDot.tensorRowsS "M4" ⟨"mpk", ⟨(.mul (.add "oAin" (.mul "i" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Ar",
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
            ShortDot.tensorRowsS "M4" ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Mid",
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
            pkRows "mpk" "VM" "Ar" (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N") (.mul (.mul (.add (.pow2 "t") "j") "M4") "N")])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .loop "j" "W" (
        .seq [
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
          .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
          pkRows "Ar" "VG" "tA" (.mul (.mul "j" "M4") "N") 0,
          .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]])]),
  .loop "i" "W" (
    .loop "k" "mb" (
      .call ⟨SampleBox, SampleBox.tm⟩ [1, "N", "K", "bxB"] [] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("k", "N")] } }])),
  .call ⟨SampleBox, SampleBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB"] [] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }],
  .loop "i" "W" (
    .seq [
      .loop "k" "mb" (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := 0, terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]),
      .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "yk", idx := { base := 0, terms := [("i", "N")] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }],
      .loop "j" "mb" (.seq [
        .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [("j", "N")] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("j", "N")] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
        .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]]),
      .loop "k" "J2" (
        .seq [
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]])]),
  .loop "t" "b" (
    .seq [
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 0] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul (.add "kE" "C2") "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 1] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]]),
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "W" "N"),
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } } "N",
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }, { buf := "yk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
  .call ⟨GDec, GDec.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "zk", idx := { base := 0, terms := [] } }],
  .loop "i" "W" (
    .seq [
      .copy { buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } } { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } } (.mul "K" "N"),
      KGC2.applyTrap,
      KGC2.addRows]),
  .call ⟨InBox, InBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }] [{ buf := "bok", idx := { base := 0, terms := [] } }],
  .loop "i" "W" KGC2.boxRows,
  .call ⟨Mask, Mask.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "bok", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]]

/-- `keyMid` with the `VecMat` dot rows of the evaluation (`tensorRows`): the same nodes
except the two tensor rows. Only used to transfer safety to `keyMid` (`safe_keyMid`). -/
noncomputable def keyMidV : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "g0", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      tensorRows "M4" ⟨"mpk", ⟨(.mul (.add "oAin" (.mul "i" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Ar",
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
            tensorRows "M4" ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Mid",
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
            pkRows "mpk" "VM" "Ar" (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N") (.mul (.mul (.add (.pow2 "t") "j") "M4") "N")])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .loop "j" "W" (
        .seq [
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
          .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
          pkRows "Ar" "VG" "tA" (.mul (.mul "j" "M4") "N") 0,
          .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]])]),
  .loop "i" "W" (
    .loop "k" "mb" (
      .call ⟨SampleBox, SampleBox.tm⟩ [1, "N", "K", "bxB"] [] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("k", "N")] } }])),
  .call ⟨SampleBox, SampleBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB"] [] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }],
  .loop "i" "W" (
    .seq [
      .loop "k" "mb" (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := 0, terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]),
      .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "yk", idx := { base := 0, terms := [("i", "N")] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }],
      .loop "j" "mb" (.seq [
        .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [("j", "N")] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("j", "N")] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
        .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]]),
      .loop "k" "J2" (
        .seq [
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]])]),
  .loop "t" "b" (
    .seq [
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 0] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul (.add "kE" "C2") "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 1] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]]),
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "W" "N"),
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } } "N",
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }, { buf := "yk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
  .call ⟨GDec, GDec.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "zk", idx := { base := 0, terms := [] } }],
  .loop "i" "W" (
    .seq [
      .copy { buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } } { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } } (.mul "K" "N"),
      KGC2.applyTrap,
      KGC2.addRows]),
  .call ⟨InBox, InBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }] [{ buf := "bok", idx := { base := 0, terms := [] } }],
  .loop "i" "W" KGC2.boxRows,
  .call ⟨Mask, Mask.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "bok", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]]

/-- The masking of the output of `keyGen`. -/
noncomputable def keyEnd : List Node := [
  .call ⟨Mask, Mask.tm⟩ [(.add (.mul 2 "Lsk") 1), 1] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "kout", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }],
  .call ⟨Const, Const.tm⟩ ["Wl", (.add (.mul 2 "Lsk") 1)] [] [{ buf := "klo", idx := { base := 0, terms := [] } }],
  .call ⟨Const, Const.tm⟩ ["Wl", 1] [] [{ buf := "flen", idx := { base := 0, terms := [] } }],
  .select { buf := "klo", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "klo", idx := { base := 0, terms := [] } } { buf := "flen", idx := { base := 0, terms := [] } }]

variable (S : ℕ)

set_option maxHeartbeats 2000000 in
theorem algorithm?_dec : ∃ a, (explutCircuit S).algorithm? "dec" = some a ∧ a.inputs = ["din", "dlen"] ∧
    a.outputs = ["dout"] ∧ (explutCircuit S).body a = .seq (decHead ++ decMid ++ decEnd) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem algorithm?_keyGen : ∃ a, (explutCircuit S).algorithm? "keyGen" = some a ∧
    a.inputs = ["kin", "klen"] ∧ a.outputs = ["kout", "klo"] ∧
    (explutCircuit S).body a = .seq (keyHead ++ keyMid ++ keyEnd) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

end AdvancedCryptography.ExpLUT.Arch
