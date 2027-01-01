import SigabaNeoStd.Lattices.GPU.Circuit.Instructions
import SigabaNeoStd.Lattices.GPU.Run.PackRun
import SigabaNeoStd.Lattices.GPU.Run.SwitchRun
import SigabaNeoStd.Lattices.GPU.Run.DecomposeRun
import SigabaNeoStd.Lattices.GPU.Run.ExtractRun
import SigabaNeoStd.Lattices.GPU.Run.TransposeRun
import SigabaNeoStd.Lattices.GPU.Run.MonomialRun
import SigabaNeoStd.Lattices.GPU.Run.SelectRun

/-! # Word kernels

The length counts 64-bit ABI words. All equalities include noncanonical representatives.
The definitions use the actual index maps, masks and reciprocals from the upstream implementation.
-/
namespace SigabaNeo.Lattices.GPU.WordOps

open Fixed.Unsigned (Word U64 Context)
open PtxSym

variable {n c : ℕ} {C : Context}

def packPolyCoeffs :=
  unaryCircuit ⟨"PackPolyCoeffs", by decide⟩ (m := 1) (n := 1) (by decide) (by decide)
    fun a _ => Word.choose ((a 0).eq (.lit 0)) (.lit 3758096384) (.lit 536870912)

def packPolyCoeffsGPU :=
  unaryKernel (m := 1) (n := 1) (by decide) (by decide) packPolyCoeffsArt []
    fun a _ => packWord (a 0)

theorem packPolyCoeffs_correct : packPolyCoeffsGPU.Correct packPolyCoeffs := by
  refine unary_correct packPolyCoeffs_ptx_decoded (by decide) pack_terminates ?_
  intro C v x i _
  simp only [Word.value_choose, Word.value_lit, Word.value_eq, decide_eq_true_eq, packWord]

def modulusSwitch (hn : 0 < n) :=
  unaryCircuit ⟨"ModulusSwitch", by decide⟩ hn hn fun a k =>
    shr ((shl (a k) 11).add (.lit 2147483648)) 32

def modulusSwitchGPU (hn : 0 < n) :=
  unaryKernel hn hn modulusSwitchArt [UInt64.ofNat n] fun a k => switchWord (a k)

theorem modulusSwitch_correct (hn : 0 < n) (h : n < 2^32) :
    (modulusSwitchGPU hn).Correct (modulusSwitch hn) := by
  refine unary_correct modulusSwitch_ptx_decoded (by simp; omega) (switch_terminates hn h) ?_
  intro C v x i _
  simp only [value_shr, Word.value_add, value_shl, Word.value_lit, switchWord]
  rfl

/-- Eight consecutive base-four digits per input word, including a possible partial last group. -/
def gadgetDecompose (hn : 0 < n) :=
  unaryCircuit ⟨"GadgetDecompose", by decide⟩ (m := (n+7)/8) (by omega) hn fun a k =>
    (shr ((a (k/8)).add (.lit 32768)) (UInt64.ofNat (16 + 2*(k%8)))).bitAnd (.lit 3)

def gadgetDecomposeGPU (hn : 0 < n) :=
  unaryKernel (m := (n+7)/8) (by omega) hn gadgetDecomposeArt [UInt64.ofNat n]
    fun a k => dcWord k (a (k/8))

theorem gadgetDecompose_correct (hn : 0 < n) (h : n < 2^31) :
    (gadgetDecomposeGPU hn).Correct (gadgetDecompose hn) := by
  refine unary_correct gadgetDecompose_ptx_decoded (by simp; omega)
    (dc_terminates hn h (by intro k hk; omega)) ?_
  intro C v x i _
  simp only [Word.value_bitAnd, value_shr, Word.value_add, Word.value_lit, dcWord]
  rfl

def transpose (hn : 0 < n) :=
  unaryCircuit ⟨"Transpose", by decide⟩ hn hn fun a k =>
    let u := a (trSrc n k)
    if k < 2 then u else
      let m := Word.choose (u.eq (.lit 0)) (.lit 0) (.lit (pick k 65537 79873))
      (Word.choose (m.lt u) u m).sub u

def transposeGPU (hn : 0 < n) :=
  unaryKernel hn hn transposeArt [UInt64.ofNat n] fun a k => trWord k (a (trSrc n k))

theorem transpose_correct (hn : 0 < n) (h : n < 2^32) (he : n % 2 = 0) :
    (transposeGPU hn).Correct (transpose hn) := by
  refine unary_correct transpose_ptx_decoded (by simp; omega) (tr_terminates hn h he) ?_
  intro C v x i _
  by_cases hi : i < 2
  · simp only [trWord, ite_eq_left hi]
  · simp only [trWord, ite_eq_right hi, Word.value_sub, Word.value_choose, Word.value_lit,
      Word.value_lt, Word.value_eq, decide_eq_true_eq]
    rfl

def extractDigit (a b : U64 C) : U64 C :=
  let y := b.add (.lit 79873)
  let z := ((Word.choose (y.lt a) a y).sub a).mul (.lit 11416)
  z.add ((z.high (.lit 230950935531526)).mul (.lit 18446744073709471743))

def extractDiv (t : U64 C) : U64 C := shr (t.high (.lit 15135369563582514079)) 32

def extractScale (a b : U64 C) : U64 C :=
  let t := shl (((extractDigit a b).mul (.lit 65537)).add a) 16
  let d := extractDiv t
  (shl d 16).add (extractDiv ((shl (t.add (d.mul (.lit 18446744068474914815))) 16).add
    (.lit 2617318400)))

private theorem extractScale_value (a b : U64 C) (x : C.Input) :
    (extractScale a b).value x = exScale (a.value x) (b.value x) := by
  simp only [extractScale, extractDiv, extractDigit, Word.value_add, Word.value_mul,
    Word.value_sub, Word.value_lit, Word.value_choose, Word.value_lt, decide_eq_true_eq,
    value_shl, value_shr, value_hi, exScale, exDiv, exDigit]
  rfl

def extract {m : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Fin 2) (mask keep : UInt64) :=
  unaryCircuit ⟨"Extract", by decide⟩ hm hn fun a k =>
    let u := a (2*k)
    ((extractScale u (a (2*k+s.val))).bitAnd (.lit mask)).add (u.bitAnd (.lit keep))

def extractGPU {m : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Fin 2) (mask keep : UInt64) :=
  unaryKernel hm hn extractArt
    [UInt64.ofNat n, UInt64.ofNat s.val, mask, keep] fun a k =>
    exWord mask keep (a (2*k)) (a (2*k+s.val))

theorem extract_correct {m : ℕ} (hm : 0 < m) (hm' : m < 2^33)
    (hn : 0 < n) (h : n < 2^32) (s : Fin 2) (mask keep : UInt64)
    (fit : ∀ k < n, 2*k+s.val < m) :
    (extractGPU hm hn s mask keep).Correct (extract hm hn s mask keep) := by
  refine unary_correct extract_ptx_decoded (by simp; omega)
    (ex_terminates hn h s.isLt fit mask keep) ?_
  intro C v x i _
  simp only [Word.value_add, Word.value_bitAnd, Word.value_lit, extractScale_value, exWord]

def multiplyMonomial (hn : 0 < n) :=
  binaryCircuit ⟨"MultiplyMonomial", by decide⟩ (m := 1) (k := 1) (by decide) (by decide) hn
    fun a b k =>
      let sign := ((shr ((shr (.lit (UInt64.ofNat k)) 1).sub (a 0)) 10).add (b 0)).bitAnd (.lit 1)
      let bit := Word.choose (sign.eq (.lit 1)) (.lit 1) (.lit 0)
      Word.choose (bit.eq (.lit 0)) (.lit (pick k 57345 69889)) (.lit (pick k 8192 9984))

def multiplyMonomialGPU (hn : 0 < n) :=
  binaryKernel (m := 1) (k := 1) (by decide) (by decide) hn multiplyMonomialArt [UInt64.ofNat n]
    fun a b k => moWord k (a 0) (b 0)

theorem multiplyMonomial_correct (hn : 0 < n) (h : n < 2^32) :
    (multiplyMonomialGPU hn).Correct (multiplyMonomial hn) := by
  refine binary_correct multiplyMonomial_ptx_decoded (by simp; omega)
    (fun a h₀ h₁ => mo_terminates hn h a (by intro j; fin_cases j <;> assumption)) ?_
  intro C a b x i _
  by_cases hi : i % 2 = 1 <;>
    simp only [Word.value_choose, Word.value_eq, Word.value_bitAnd, Word.value_lit,
      Word.value_add, Word.value_sub, value_shr, decide_eq_true_eq, moWord, moFlag,
      pick, hi, ↓reduceIte] <;> rfl

def dot (a s : Wires C) (base : ℕ) : ℕ → U64 C
  | 0 => .lit 0
  | t+1 => ((s t).mul (a (base+t))).add (dot a s base t)

theorem dot_value (a s : Wires C) (x : C.Input) (b t : ℕ) :
    (dot a s b t).value x = dotAcc (fun i => (a i).value x) (fun i => (s i).value x) b t := by
  induction t with
  | zero => exact Word.value_lit 0 x
  | succ t ih => rw [dot, dotAcc, Word.value_add, Word.value_mul, ih]

def row (c : ℕ) (a s : Wires C) (k : ℕ) : U64 C :=
  (dot a s (k*c) c).bitAnd (.lit 4294967295)

theorem row_value (c : ℕ) (a s : Wires C) (x : C.Input) (k : ℕ) :
    (row c a s k).value x = selWord c (fun i => (a i).value x) (fun i => (s i).value x) k := by
  rw [row, Word.value_bitAnd, Word.value_lit, dot_value]
  rfl

def rowSelectSum (hn : 0 < n) (hc : 0 < c) :=
  binaryCircuit ⟨"RowSelectSum", by decide⟩ (Nat.mul_pos hn hc) hc hn (row c)

def rowSelectSumGPU (hn : 0 < n) (hc : 0 < c) :=
  binaryKernel (Nat.mul_pos hn hc) hc hn rowSelectSumArt
    [UInt64.ofNat n, UInt64.ofNat c] (selWord c)

private theorem cells_lt {m n c : ℕ}
    (h : 8*m + 8*c + 8*n + 2*8 + (68*1024*1024 + 72) < 2^47) : m < 2^60 := by omega

theorem rowSelectSum_correct (hn : 0 < n) (hc : 0 < c) (h : n < 2^32) (h' : c < 2^32)
    (hsize : 8*(n*c) + 8*c + 8*n + 2*8 + (68*1024*1024 + 72) < 2^47) :
    (rowSelectSumGPU hn hc).Correct (rowSelectSum hn hc) := by
  refine binary_correct rowSelectSum_ptx_decoded hsize
    (sel_terminates hn h hc h' (cells_lt hsize)) ?_
  exact fun a s x k _ => row_value _ a s x k

/-- The two registered kernels use exactly the same row circuit for
630 columns, including the one-row scalar result. -/
abbrev batchInnerProduct (hn : 0 < n) := rowSelectSum hn (by decide : 0 < 630)

def batchInnerProductGPU (hn : 0 < n) :=
  binaryKernel (Nat.mul_pos hn (by decide : 0 < 630)) (by decide : 0 < 630) hn innerProductArt
    [UInt64.ofNat n] (selWord 630)

theorem batchInnerProduct_correct (hn : 0 < n) (h : n < 2^32) :
    (batchInnerProductGPU hn).Correct (batchInnerProduct hn) := by
  refine binary_correct innerProduct_ptx_decoded (by simp; omega) (dot_terminates hn h) ?_
  exact fun a s x k _ => row_value _ a s x k

abbrev innerProduct := batchInnerProduct (by decide : 0 < 1)
abbrev innerProductGPU := batchInnerProductGPU (by decide : 0 < 1)

theorem innerProduct_correct : innerProductGPU.Correct innerProduct :=
  batchInnerProduct_correct _ (by decide)

/-- The registered slice consumes 1024 pairs of CRT limbs. -/
abbrev slice := extract (by decide : 0 < 2048) (by decide : 0 < 1024) 1 4294967295 0
abbrev sliceGPU := extractGPU (by decide : 0 < 2048) (by decide : 0 < 1024) 1 4294967295 0

theorem slice_correct : sliceGPU.Correct slice :=
  extract_correct _ (by decide) _ (by decide) _ _ _ (by
    intro j hj
    change 2*j+1 < 2048
    omega)

/-- The one-coefficient ABI has two profiles, selected by public shape. -/
def extractSize (ring : Bool) := if ring then 2048 else 1

theorem extractSize_pos (ring : Bool) : 0 < extractSize ring := by cases ring <;> decide

abbrev extractCoefficient (ring : Bool) :=
  extract (extractSize_pos ring) (by decide : 0 < 1) (if ring then 1 else 0)
    (if ring then 4294967295 else 0) (if ring then 0 else 4294967295)

abbrev extractCoefficientGPU (ring : Bool) :=
  extractGPU (extractSize_pos ring) (by decide : 0 < 1) (if ring then 1 else 0)
    (if ring then 4294967295 else 0) (if ring then 0 else 4294967295)

theorem extractCoefficient_correct (ring : Bool) :
    (extractCoefficientGPU ring).Correct (extractCoefficient ring) := by
  apply extract_correct
  · cases ring <;> decide
  · decide
  · intro j hj
    obtain rfl : j = 0 := by omega
    cases ring <;> decide

end SigabaNeo.Lattices.GPU.WordOps
