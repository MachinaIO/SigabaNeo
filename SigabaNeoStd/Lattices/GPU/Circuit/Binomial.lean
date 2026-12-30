import SigabaNeoStd.Circuit.Unsigned.Share
import SigabaNeoStd.Lattices.GPU.Circuit.Draw
import SigabaNeoStd.Lattices.GPU.Run.NoiseRun
import SigabaNeoStd.Lattices.GPU.Run.CbdRun

/-! # Difference-of-popcount samplers

The word opcode called `gaussian_sample` consumes two adjacent 129-bit windows.
The RNS variant uses two independently byte-aligned windows of `eta` bits. Both use the same
subtraction circuit. Neither law is replaced with an ideal Gaussian.
-/
namespace SigabaNeo.Lattices.GPU
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word Context U64)

namespace Binomial
variable {C : Context} {c l : ℕ}

theorem coinBit_eq (r : BitVec (8*c)) (j : ℕ) (hj : j < 8*c) :
    coinBit (tapeBytes r.toFin) j = (r.toNat >>> j) % 2 := by
  rw [coinBit, tapeBytes_get _ _ (by omega), Nat.and_one_is_mod]
  change (((r.toNat / 2 ^ (8*(j/8))) % 2^8) >>> (j%8)) % 2^1 = (r.toNat >>> j) % 2^1
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 1
  · have he : k = 0 := by omega
    subst k
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt j (by decide : 0 < 8)), Bool.true_and, Nat.mod_add_div]
  · simp only [Nat.testBit_mod_two_pow, decide_eq_false hk, Bool.false_and]

def count (u : Word C l) (b : ℕ) : ℕ → U64 C
  | 0 => .lit 0
  | j+1 => ((u.slice (b+j) 1).slice 0 64).add (count u b j)

theorem count_value (u : Word C (8*c)) (x : C.Input) (b m : ℕ) (h : b+m ≤ 8*c) :
    (count u b m).value x = UInt64.ofNat (coinSum (tapeBytes (u.bits x).toFin) b m) := by
  induction m with
  | zero => exact Word.value_lit 0 x
  | succ m ih =>
    rw [count, coinSum, Word.value_add, ih (by omega), UInt64.ofNat_add, coinBit_eq _ _ (by omega)]
    congr 1
    apply UInt64.toNat_inj.mp
    change (((u.slice _ _).slice _ _).bits x).toNat = _
    rw [Word.bits_slice, Word.bits_slice, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, UInt64.toNat_ofNat']

def diff (q : ℕ) (a b : U64 C) : U64 C :=
  a.share b fun u v => (Word.choose (u.lt v) ((Word.lit (UInt64.ofNat q)).add u) u).sub v

theorem diff_value (q : ℕ) (a b : U64 C) (x : C.Input) {m n : ℕ}
    (ha : a.value x = UInt64.ofNat m) (hb : b.value x = UInt64.ofNat n)
    (hm : m < 2^64) (hn : n < 2^64) (hq : n ≤ q) :
    (diff q a b).value x = UInt64.ofNat (if n ≤ m then m - n else q + m - n) := by
  simp only [diff, Word.value_share, Word.value_sub, Word.value_choose,
    Word.value_lt, Word.value_lit, Word.value_add, Word.value_first, Word.value_second, ha, hb,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]
  by_cases h : n ≤ m
  · rw [ite_eq_left h, ite_eq_right (by simp [h]), UInt64.ofNat_sub h]
  · rw [ite_eq_right h, ite_eq_left (by simp [Nat.lt_of_not_ge h]),
      UInt64.ofNat_sub (by omega : n ≤ q + m), UInt64.ofNat_add]

def windows (q i j m : ℕ) (u : Word C l) : U64 C := diff q (count u i m) (count u j m)

theorem windows_value (q i j m : ℕ) (u : Word C (8*c)) (x : C.Input)
    (hi : i+m ≤ 8*c) (hj : j+m ≤ 8*c) (hm : m < 2^64) (hq : m ≤ q) :
    (windows q i j m u).value x =
      let r := tapeBytes (u.bits x).toFin
      let a := coinSum r i m
      let b := coinSum r j m
      UInt64.ofNat (if b ≤ a then a-b else q+a-b) :=
  diff_value q _ _ x (count_value u x i m hi) (count_value u x j m hj)
    (lt_of_le_of_lt (coinSum_le ..) hm) (lt_of_le_of_lt (coinSum_le ..) hm)
    (le_trans (coinSum_le ..) hq)

end Binomial

namespace WordOps
open Binomial
variable {n : ℕ}

def gaussianSample (hn : 0 < n) (q : ℕ) :=
  draw ⟨"GaussianSample", by decide⟩ (c := (n*258+7)/8) (by omega) (wordsWidth n hn)
    fun u => Word.collect (fun i => windows q (i*258) (i*258+129) 129 u) n

def gaussianSampleGPU (hn : 0 < n) (q : ℕ) :=
  wordSampler hn gaussianSampleArt [UInt64.ofNat n, UInt64.ofNat q] ((n*258+7)/8)
    fun r i => UInt64.ofNat (noiseVal q r i)

theorem noiseVal_eq (q : ℕ) (b : ByteArray) (i : ℕ) :
    noiseVal q b i =
      let a := coinSum b (i*258) 129
      let v := coinSum b (i*258+129) 129
      if v ≤ a then a-v else q+a-v := by
  have diff_eq (a b : ℕ) (ha : a ≤ 129) (hb : b ≤ 129) :
      (if b ≤ a then a-b else q+a-b) =
      (if 129+a-b < 129 then 129+a-b+q-129 else 129+a-b-129) := by
    split_ifs <;> omega
  exact (diff_eq _ _ (coinSum_le ..) (coinSum_le ..)).symm

theorem gaussianSample_correct (hn : 0 < n) (h : n < 2^32) (q : ℕ) (lo : 129 < q) (hi : q ≤ 2^33) :
    (gaussianSampleGPU hn q).Correct (gaussianSample hn q) := by
  unfold gaussianSampleGPU gaussianSample
  refine wordSampler_correct (g := fun u i => windows q (i*258) (i*258+129) 129 u)
    gaussianSample_ptx_decoded (by simp; omega) (noise_terminates hn h lo hi) ?_
  intro C u x k hk
  rw [windows_value _ _ _ _ u x (by omega) (by omega) (by decide) (by omega)]
  exact congrArg UInt64.ofNat (noiseVal_eq _ _ _).symm

theorem gaussianSample_distribution (hn : 0 < n) (h : n < 2^32) (q : ℕ)
    (lo : 129 < q) (hi : q ≤ 2^33) (x : Env []) :
    (uniformCoinBytes ((n*258+7)/8)).map ((gaussianSampleGPU hn q).run x) =
      (gaussianSample hn q).circuit.law x :=
  (gaussianSample_correct hn h q lo hi).distribution x

end WordOps

namespace Rns
open Binomial

private theorem cbd_positive (p : RnsCbdParam) (h : rnsCbdSampleFits p) : 0 < cbdCoinBytes p.N p.eta :=
  Nat.mul_pos h.1 (by have := h.2.2.2.1; unfold cbdHalfBytes; omega)

def cbdSample (p : RnsCbdParam) (h : rnsCbdSampleFits p) :=
  let b := cbdHalfBytes p.eta
  draw ⟨"RnsCbdSample", by decide⟩ (cbd_positive p h) (wordsWidth p.N h.1) fun u =>
    Word.collect (fun i => windows p.q (8*(2*i*b)) (8*(2*i*b+b)) p.eta u) p.N

def cbdSampleGPU (p : RnsCbdParam) (h : rnsCbdSampleFits p) :=
  wordSampler h.1 rnsCbdSampleArt
    [UInt64.ofNat p.N, UInt64.ofNat p.q, UInt64.ofNat p.eta, UInt64.ofNat (cbdHalfBytes p.eta)]
    (cbdCoinBytes p.N p.eta) fun r i => rawCbdWord p.q p.eta (cbdHalfBytes p.eta) r i

theorem cbdSample_correct (p : RnsCbdParam) (h : rnsCbdSampleFits p) :
    (cbdSampleGPU p h).Correct (cbdSample p h) := by
  have ⟨_, hn, _, _, hq, hm, _⟩ := h
  let b := cbdHalfBytes p.eta
  have hb : p.eta ≤ 8*b ∧ b ≤ 32 := by unfold b cbdHalfBytes; omega
  unfold cbdSampleGPU cbdSample
  dsimp only
  refine wordSampler_correct (g := fun u i => windows p.q (8*(2*i*b)) (8*(2*i*b+b)) p.eta u)
    rnsCbdSample_ptx_decoded ?_ (rnsCbdSample_ptx_terminates p h) ?_
  · have he : cbdCoinBytes p.N p.eta ≤ p.N * 64 := Nat.mul_le_mul_left _ (by change 2*b ≤ 64; omega)
    simp
    omega
  · intro C u x i hi
    have he : 8*(2*i*b+b)+p.eta ≤ 8*cbdCoinBytes p.N p.eta := by
      change _ ≤ 8*(p.N*(2*b))
      have := Nat.mul_le_mul_right (2*b) (show i+1 ≤ p.N from hi)
      nlinarith
    rw [windows_value _ _ _ _ u x (by omega) he (by omega) (by omega)]
    rfl

theorem cbdSample_distribution (p : RnsCbdParam) (h : rnsCbdSampleFits p) (x : Env []) :
    (uniformCoinBytes (cbdCoinBytes p.N p.eta)).map ((cbdSampleGPU p h).run x) =
      (cbdSample p h).circuit.law x :=
  (cbdSample_correct p h).distribution x

end Rns
end SigabaNeo.Lattices.GPU
