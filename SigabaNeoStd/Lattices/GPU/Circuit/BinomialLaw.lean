import SigabaNeoStd.Lattices.GPU.Circuit.Binomial
import SigabaNeoStd.Lattices.CoinMaps
import SigabaNeoStd.Lattices.ModuleLWE.Parameters
import CslibFrontier.Probability.PMF.Uniform

/-! # The exact independent centered-binomial laws

One argument handles both bit-packed and byte-aligned windows. An
embedding selects the used bits. Pullback preserves the uniform product
measure even when unused padding occurs between consecutive windows.
-/
namespace SigabaNeo.Lattices.GPU

open Fixed Hardware Cslib

namespace Binomial

set_option maxHeartbeats 1400000

variable {c n η d q : ℕ}

private abbrev Pairs (e : ℕ) := (Fin e → Bool) × (Fin e → Bool)

private def group (n e : ℕ) :
    ((Fin n × (Fin e ⊕ Fin e)) → Bool) ≃ (Fin n → Pairs e) :=
  (Equiv.curry _ _ _).trans
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))

private def offset (stride : ℕ) : Fin η ⊕ Fin η → ℕ
  | .inl j => j.val
  | .inr j => stride + j.val

private theorem offset_lt (h : η ≤ d) (j : Fin η ⊕ Fin η) : offset d j < d+d := by
  cases j <;> simp only [offset] <;> omega

private def slots (h : η ≤ d) (hc : n*(d+d) ≤ 8*c) :
    (Fin n × (Fin η ⊕ Fin η)) ↪ Fin (8*c) where
  toFun p := ⟨p.1.val*(d+d) + offset d p.2, by
    have := Nat.mul_le_mul_right (d+d) (show p.1.val + 1 ≤ n from p.1.isLt)
    rw [Nat.succ_mul] at this
    have := offset_lt h p.2
    omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have eq : i.val*(d+d) + offset d j = k.val*(d+d) + offset d l := congrArg Fin.val he
    have hj := offset_lt h j
    have hl := offset_lt h l
    have hik : i = k := by
      rcases lt_trichotomy i.val k.val with lt|eq|gt
      · have := Nat.mul_le_mul_right (d+d) lt
        rw [Nat.succ_mul] at this
        omega
      · exact Fin.ext eq
      · have := Nat.mul_le_mul_right (d+d) gt
        rw [Nat.succ_mul] at this
        omega
    subst k
    congr 1
    have e := Nat.add_left_cancel eq
    cases j <;> cases l <;> simp only [offset] at e <;>
      first | omega | (congr 1; apply Fin.ext; omega)

private theorem sum_eq (r : ByteArray) (base len : ℕ) :
    coinSum r base len = ∑ i ∈ Finset.range len, coinBit r (base+i) := by
  induction len with
  | zero => simp [coinSum]
  | succ len ih => rw [coinSum, ih, Finset.sum_range_succ, Nat.add_comm (coinBit _ _)]

private theorem window (r : Tape (8*c)) (base : ℕ) (h : base+η ≤ 8*c) :
    coinSum (tapeBytes r) base η =
      (Finset.univ.filter fun j : Fin η =>
        (bitsEquiv (8*c)).symm r ⟨base+j.val, by omega⟩).card := by
  rw [sum_eq, ← Fin.sum_univ_eq_sum_range]
  let f := fun j : Fin η => (bitsEquiv (8*c)).symm r ⟨base+j.val, by omega⟩
  trans ∑ j : Fin η, if f j then 1 else 0
  · refine Finset.sum_congr rfl fun j _ => ?_
    have b : (if f j then 1 else 0) = (f j).toNat := by cases f j <;> rfl
    have he (i : Fin 2) : (finTwoEquiv i).toNat = i.val := by fin_cases i <;> rfl
    rw [b]
    refine (coinBit_eq (BitVec.ofFin r) (base+j.val) (by omega)).trans ?_
    rw [Nat.shiftRight_eq_div_pow]
    exact (he ⟨r.val / 2^(base+j.val) % 2, Nat.mod_lt _ (by decide)⟩).symm
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private theorem difference [NeZero q] {a b : ℕ} (ha : a < q) (hb : b < q) :
    (if b ≤ a then a-b else q+a-b) = ((a : ZMod q) - (b : ZMod q)).val := by
  split
  · rw [← Nat.mod_eq_of_lt (show a-b < q by omega), ← ZMod.val_natCast, Nat.cast_sub (by omega)]
  · rw [← Nat.mod_eq_of_lt (show q+a-b < q by omega), ← ZMod.val_natCast, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self, zero_add]

/-- The entire encoded vector, including the high padding in each 64-bit word. -/
def encode (hn : 0 < n) (z : Fin n → ZMod q) : Env [port n hn] :=
  .cons ⟨packResidues z⟩ .nil

private theorem vector_law [NeZero q] (hn : 0 < n) (hq : η < q)
    (h : η ≤ d) (hc : n*(d+d) ≤ 8*c) (f : ByteArray → Words)
    (hf : ∀ b i, f b i =
      let a := coinSum b (i*(d+d)) η
      let v := coinSum b (i*(d+d)+d) η
      UInt64.ofNat (if v ≤ a then a-v else q+a-v)) :
    (uniformCoinBytes c).map (fun b => output hn (f b)) =
      (Probability.PMF.pi (fun _ : Fin n => ModuleLWE.coeffLaw q (.cbd η))).map (encode hn) := by
  rw [tapeBytes_map, Fixed.law]
  simp only [ModuleLWE.coeffLaw]
  rw [Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_map_equiv (group n η),
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (slots h hc),
    ← Probability.PMF.uniformOfFintype_map_equiv (bitsEquiv (8*c)).symm]
  simp only [PMF.map_comp, Int.cast_natCast]
  apply congrArg (fun g => (Probability.PMF.uniformOfFintype (Tape (8*c))).map g)
  funext r
  apply congrArg (fun a => Bundle.cons (Val.mk (t := port n hn) a) .nil)
  unfold packResidues
  apply word_ext
  intro i hi
  rw [read_packWords _ _ hi, read_packWords _ _ hi, dite_eq_left hi, hf]
  have bound := Nat.mul_le_mul_right (d+d) (show i+1 ≤ n from hi)
  rw [Nat.succ_mul] at bound
  simp only [Function.comp_apply]
  rw [difference ((coinSum_le ..).trans_lt hq) ((coinSum_le ..).trans_lt hq),
    window r _ (by omega), window r _ (by omega)]
  simp only [Nat.add_assoc]
  rfl

end Binomial

theorem WordOps.gaussianSample_coeffLaw {n : ℕ} (hn : 0 < n) (h : n < 2^32)
    (q : ℕ) [NeZero q] (lo : 129 < q) (hi : q ≤ 2^33) (x : Env []) :
    (WordOps.gaussianSample hn q).circuit.law x =
      (Probability.PMF.pi (fun _ : Fin n => ModuleLWE.coeffLaw q (.cbd 129))).map
        (Binomial.encode hn) := by
  rw [← WordOps.gaussianSample_distribution hn h q lo hi]
  refine Binomial.vector_law hn lo (d := 129) le_rfl (by omega)
    (fun b i => UInt64.ofNat (noiseVal q b i)) ?_
  intro b i
  exact congrArg UInt64.ofNat (WordOps.noiseVal_eq q b i)

theorem Rns.cbdSample_coeffLaw (p : RnsCbdParam) [NeZero p.q] (h : rnsCbdSampleFits p) (x : Env []) :
    (Rns.cbdSample p h).circuit.law x =
      (Probability.PMF.pi (fun _ : Fin p.N => ModuleLWE.coeffLaw p.q (.cbd p.eta))).map
        (Binomial.encode h.1) := by
  rw [← Rns.cbdSample_distribution p h]
  let t := cbdHalfBytes p.eta
  have hq := h.2.2.2.2.1
  refine Binomial.vector_law h.1 (show p.eta < p.q by omega) (d := 8*t)
    (by unfold t cbdHalfBytes; omega) (by unfold cbdCoinBytes t; apply le_of_eq; ring)
    (rawCbdWord p.q p.eta t) ?_
  intro b i
  simp only [rawCbdWord, cbdBitSum, show 8*(2*i*t) = i*(8*t+8*t) by ring, show 8*(2*i*t+t) = i*(8*t+8*t)+8*t by ring]

end SigabaNeo.Lattices.GPU
