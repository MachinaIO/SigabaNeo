import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs

/-!
# The two integer prefixes and their binary64 conversions

Instructions 561 to 569 of decision_first_kernel join the two top words of each bound into
a 64-bit prefix, convert the lower prefix rounding down and the incremented upper prefix
rounding up, and scale both by `2^-32`. This file holds the word arithmetic and shows that
each floating-point instruction has a specified result below `2^64`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2048

/-- The conversion of an unsigned 64-bit integer to binary64 in rounding mode `m`. -/
abbrev convertOp (m : Mode) : AluOp := .fcvt (.int 64 false) f64 1 1 m false false false

/-- The binary64 multiplication rounded to nearest. -/
abbrev convertMul : AluOp := Double.PTX.alu .mul .rn

/-- The binary64 word of `2^-32`, the immediate of instructions 563 and 569. -/
abbrev convertScale : ℕ := 4463067230724161536

/-- A rounded nonnegative value is a 64-bit word. -/
theorem convertRound_lt {m : Mode} {n d : ℕ} {q : ℤ} {w : ℕ}
    (h : f64.round m false false (.num false n d q) = some w) : w < 2^64 := by
  have hm : f64.maxFin = 2047 * 2^52 - 1 := by decide +kernel
  have hi : f64.inf false = some (2047 * 2^52) := by decide +kernel
  have hs : f64.sign false = 0 := rfl
  rw [Fmt.round] at h
  generalize (if n = 0 then 0 else f64.mag m false false n d q) = b at h
  simp only [hs,hm,hi,Nat.zero_add,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h
  split_ifs at h <;> cases h <;> omega

/-- A conversion whose rounding is known is specified and returns the rounded word. -/
theorem convertOp_of {m : Mode} {n w : ℕ} (hn : n < 2^64)
    (h : f64.round m false false (.num false n 1 0) = some w) :
    (convertOp m).unspec [n] = none ∧ Double.PTX.fromWord m n = w := by
  have ex : (Lachesis.CvtSrc.int 64 false).ex false n = .num false n 1 0 := by
    change Ex.num (decide (((n % 2^64 : ℕ) : ℤ) < 0)) (n % 2^64 : ℕ) 1 0 = _
    rw [Nat.mod_eq_of_lt hn]
    simp
  constructor
  · simp [AluOp.unspec,AluOp.lanes,show List.range 1 = [0] by rfl,ex,Lachesis.cvtFtz,h]
  · simp [Double.PTX.fromWord,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,ex,
      Lachesis.cvtFtz,h]

/-- Scaling a represented value by `2^-32` is specified and returns a 64-bit word. -/
theorem convertScale_ok {a : ℕ} {x : ℝ} (ha : Double.Represents false a x)
    (h : Double.InRange (x / 2^32)) :
    convertMul.unspec [a,convertScale] = none ∧ Double.PTX.shr a 32 < 2^64 := by
  obtain ⟨s,e,he,rfl⟩ := ha
  have hf : f64.ex false convertScale = .num false (2^52) 1 (-84) := by decide +kernel
  have v : ((s*2^52 : ℕ) : ℝ) * 2^(e+(-84)) = (s:ℝ) * 2^e / 2^32 := by
    rw [Nat.cast_mul,zpow_add₀ (by norm_num)]
    norm_num
    ring
  have v' : ((s*2^52 : ℕ) : ℝ) * 2^(e+(-84)) = (s:ℝ) * 2^(e+(-32)) := by
    rw [v,zpow_add₀ (by norm_num)]
    norm_num
    ring
  obtain ⟨w,hw,-⟩ := Double.round_shift false (s*2^52) (e+(-84)) (Double.significand_lt he) v'
    (by rwa [v])
  have r : f64.round .rn false false (Arith.mul.eval .rn
      ([a,convertScale].map (f64.ex false))) = some w := by
    simp only [List.map_cons,List.map_nil,he,hf,Arith.eval,Ex.mul]
    exact hw
  have t := Double.PTX.evaluated r
  refine ⟨t.2,?_⟩
  change convertMul.apply [a,convertScale] < 2^64
  rw [t.1]
  exact convertRound_lt hw

/-- The lower conversion and its scaling. -/
theorem convertDown {n : ℕ} (hn : n < 2^64) :
    (convertOp .rm).unspec [n] = none ∧ Double.PTX.fromWord .rm n < 2^64 ∧
      convertMul.unspec [Double.PTX.fromWord .rm n,convertScale] = none ∧
      Double.PTX.shr (Double.PTX.fromWord .rm n) 32 < 2^64 := by
  have e : (n:ℝ) / (1:ℕ) * (2:ℝ)^(0:ℤ) = n := by simp
  obtain ⟨⟨w,hw,-⟩,-⟩ := Double.directed_round n 1 0 (by decide)
    (by rw [e]; exact Double.PTX.inRange_nat n hn)
  obtain ⟨a,b⟩ := convertOp_of hn hw
  have c := convertScale_ok (Double.PTX.fromWord_eq hn).1
    ((Double.PTX.shrink (Double.PTX.fromWord_eq hn).1 (Double.PTX.word_value hn).1
      (k := 32) (by decide)).2.range (by decide) (by decide))
  exact ⟨a,b ▸ convertRound_lt hw,c⟩

/-- The upper conversion and its scaling. -/
theorem convertUp {n : ℕ} (hn : n < 2^64) :
    (convertOp .rp).unspec [n] = none ∧ Double.PTX.fromWord .rp n < 2^64 ∧
      convertMul.unspec [Double.PTX.fromWord .rp n,convertScale] = none ∧
      Double.PTX.shr (Double.PTX.fromWord .rp n) 32 < 2^64 := by
  have e : (n:ℝ) / (1:ℕ) * (2:ℝ)^(0:ℤ) = n := by simp
  obtain ⟨-,⟨w,hw,-⟩⟩ := Double.directed_round n 1 0 (by decide)
    (by rw [e]; exact Double.PTX.inRange_nat n hn)
  obtain ⟨a,b⟩ := convertOp_of hn hw
  have c := convertScale_ok (Double.PTX.fromWord_eq hn).2
    ((Double.PTX.shrink (Double.PTX.fromWord_eq hn).2 (Double.PTX.word_value hn).2
      (k := 32) (by decide)).2.range (by decide) (by decide))
  exact ⟨a,b ▸ convertRound_lt hw,c⟩

/-- Words 6 and 7 of a value below `2^256` form its prefix above bit 192. -/
theorem convertPrefix {n : ℕ} (hn : n < 2^256) :
    Fixed.word n 7 * 2^32 + Fixed.word n 6 = n / 2^192 := by
  have e : n / 2^(32*7) = n / 2^192 / 2^32 := by
    rw [Nat.div_div_eq_div_mul]
    rfl
  have l : n / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hn
  unfold Fixed.word
  rw [e]
  change n / 2^192 / 2^32 % 2^32 * 2^32 + n / 2^192 % 2^32 = _
  omega

theorem convertPrefix_lt {n : ℕ} (hn : n < 2^232) : n / 2^192 + 1 < 2^64 := by
  have l : n / 2^192 < 2^40 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hn
  omega

/-- Instruction 561 joins the two lower words. -/
theorem convertJoin {n : ℕ} (hn : n < 2^256) :
    (AluOp.add 64).apply [(u (Fixed.word n 7 * 2^32)).toNat,(u (Fixed.word n 6)).toNat] =
      (u (n / 2^192)).toNat := by
  have h7 := Fixed.word_lt n 7
  have h6 := Fixed.word_lt n 6
  have e := convertPrefix hn
  have l : n / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hn
  change ((u _).toNat + (u _).toNat) % 2^64 = _
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt l]
  omega

/-- Instruction 564 keeps a word. -/
theorem convertKeep (n k : ℕ) :
    (AluOp.cvt 64 32 false).apply [(u (Fixed.word n k)).toNat] = (u (Fixed.word n k)).toNat := by
  have h := Fixed.word_lt n k
  rw [word_nat]
  change Fixed.word n k % 2^32 % 2^64 = _
  omega

/-- Instruction 565 extracts word 6 of the rounded sum from accumulator 6. -/
theorem convertMask (x y : ℕ) :
    (AluOp.and 64).apply [(addAcc x y 6).toNat,(u 4294967295).toNat] =
      (u (Fixed.word (x+y+256) 6)).toNat := by
  rw [← addAcc_low]
  change ((addAcc x y 6).toNat &&& (4294967295 : UInt64).toNat) % 2^64 = _
  rw [← UInt64.toNat_and,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-- Instruction 566 inserts word 7 above word 6. -/
theorem convertInsert {n : ℕ} (hn : n < 2^256) :
    (AluOp.bfi 64).apply [(u (Fixed.word n 7)).toNat,(u (Fixed.word n 6)).toNat,
      (u 32).toNat,(u 32).toNat] = (u (n / 2^192)).toNat := by
  have h7 := Fixed.word_lt n 7
  have h6 := Fixed.word_lt n 6
  have e := convertPrefix hn
  have l : n / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hn
  rw [bfi64_ok,toNat_ofNat_lt l]
  change (UInt64.ofNat (joinBits 32 (u (Fixed.word n 7)).toNat (u (Fixed.word n 6)).toNat
    % 2^64)).toNat = _
  rw [toNat_ofNat_lt (Nat.mod_lt _ (by decide)),word_nat,word_nat]
  unfold joinBits
  omega

/-- Instruction 567 increments the upper prefix. -/
theorem convertSucc {n : ℕ} (hn : n + 1 < 2^64) :
    (AluOp.add 64).apply [(u n).toNat,(u 1).toNat] = (u (n+1)).toNat := by
  change ((u n).toNat + 1) % 2^64 = _
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt hn]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
