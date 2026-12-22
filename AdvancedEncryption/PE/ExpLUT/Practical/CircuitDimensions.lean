import PE.ExpLUT.Practical.CircuitEncCost

/-! Extract the layout bounds already enforced by Fits. Neither the
declared branching depth nor the CDT precision is bounded by this argument. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved
open SigabaNeo FinitePE BlockSampler
noncomputable section
set_option maxHeartbeats 600000

structure Dimensions (P : ℕ → Params) : Prop where
  n : PolyCost (fun i => (P i).n) 0
  limbs : PolyCost (fun i => (P i).qPrimes.length) 0
  left : PolyCost (fun i => (P i).mBar) 0
  tau : PolyCost (fun i => (P i).tau) 0
  ell : PolyCost (fun i => (P i).ell) 0
  helpers : PolyCost (fun i => FinitePE.helpers (P i)) 0
  companions : PolyCost (fun i => AdvancedEncryption.ExpLUT.Practical.companions (P i)) 0
  alphabet : PolyCost (fun i => (P i).alphabet) 0
  key : PolyCost (fun i => (P i).keyLength) 0
  w : PolyCost (fun i => (P i).w) 0
  W : PolyCost (fun i => (P i).W) 0
  r : PolyCost (fun i => (P i).r) 0

private theorem dedup (l : List ℕ) : l.eraseDups.length ≤ l.length := by
  have aux (a b : List ℕ) :
      (List.eraseDupsBy.loop (· == ·) a b).length ≤ a.length+b.length := by
    induction a generalizing b with
    | nil => simp [List.eraseDupsBy.loop]
    | cons x a ih =>
      rw [List.eraseDupsBy.loop,List.length_cons]
      split
      · exact (ih b).trans (by omega)
      · exact (ih (x::b)).trans (by simp; omega)
  exact (aux l []).trans (by simp)

private theorem helper (p : Params) :
    p.helperIndices.length ≤ (p.r*(p.B-1))+(p.r*(p.B-1)) := by
  simp only [Params.helperIndices,List.length_mergeSort,List.length_map,Params.helperExponents]
  apply (dedup _).trans
  simp only [List.length_append,List.length_map,Params.switchingExponents,List.length_flatMap,
    List.length_range,List.map_const',List.sum_replicate_nat]
  exact le_rfl

private theorem layout {p : Params} (h : FinitePE.Fits p) :
    p.mB+companions p ≤ 2^64 ∧ p.ell ≤ companions p ∧
    p.W ≤ 32768 ∧ p.w ≤ p.W ∧ p.alphabet ≤ p.W ∧ p.r ≤ p.W ∧ p.B ≤ p.W ∧ p.mc ≤ p.mBar := by
  obtain ⟨_,basis,hb,_,_,ht,_,_,hw,ha,hB,hr,hW,hw',dvd,_,mc,_⟩ := h.alg
  have len : 0 < p.qPrimes.length := List.length_pos_iff.mpr basis.1
  have l : 0 < p.digitsPerLimb := by
    have := basis.2.2.2.1
    exact Nat.div_pos (by omega) hb
  have t : 0 < p.tau := by rw [ht]; exact Nat.mul_pos len l
  have a := Nat.le_mul_of_pos_right (p.mB+companions p) h.hn
  have b := Nat.le_mul_of_pos_right ((p.mB+companions p)*p.n) (Nat.mul_pos (by decide : 0 < 2) len)
  refine ⟨(a.trans b).trans h.indices.le,?_,?_,?_,?_,?_,?_,mc⟩
  · unfold companions
    exact (((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by decide) t))).trans (Nat.le_mul_of_pos_right _ t)).trans
        (Nat.le_mul_of_pos_right _ (by decide))
  · have := (Nat.le_of_dvd h.hn dvd).trans h.dimension
    omega
  · rw [hw']; exact Nat.le_mul_of_pos_right _ ha
  · rw [hw']; exact Nat.le_mul_of_pos_left _ hw
  · rw [hW]; exact p.r.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB _)
  · rw [hW]; exact (Nat.pow_one p.B).symm.le.trans (Nat.pow_le_pow_right (by omega) hr)

variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
include H

theorem dimensions : Dimensions P := by
  have s := fun i => layout (H i)
  have left : PolyCost (fun i => (P i).mBar) 0 := (PolyCost.const (2^64)).mono fun i =>
    (Nat.le_add_right _ (P i).tau).trans ((Nat.le_add_right _ _).trans (s i).1)
  have tau : PolyCost (fun i => (P i).tau) 0 := (PolyCost.const (2^64)).mono fun i =>
    (Nat.le_add_left _ (P i).mBar).trans ((Nat.le_add_right _ _).trans (s i).1)
  have c : PolyCost (fun i => companions (P i)) 0 := (PolyCost.const (2^64)).mono fun i =>
    (Nat.le_add_left _ _).trans (s i).1
  have W : PolyCost (fun i => (P i).W) 0 := (PolyCost.const 32768).mono fun i => (s i).2.2.1
  have r : PolyCost (fun i => (P i).r) 0 := W.mono fun i => (s i).2.2.2.2.2.1
  have B : PolyCost (fun i => (P i).B-1) 0 := W.mono fun i =>
    (Nat.sub_le _ _).trans (s i).2.2.2.2.2.2.1
  have mc : PolyCost (fun i => (P i).mc) 0 := left.mono fun i => (s i).2.2.2.2.2.2.2
  have d : PolyCost (fun i => (P i).helperIndices.length) 0 :=
    ((r.mul B).add (r.mul B)).mono fun i => helper _
  have m := (PolyCost.const 2).mul tau
  have key := (W.mul ((((left.add tau).add (mc.mul tau)).add (PolyCost.const 1)).add
    (d.mul m))).add m
  exact ⟨(PolyCost.const 32768).mono fun i => (H i).dimension,
    (PolyCost.const 32).mono fun i => (H i).towers,left,tau,c.mono fun i => (s i).2.1,
    d.mul m,c,W.mono fun i => (s i).2.2.2.2.1,key,W.mono fun i => (s i).2.2.2.1,W,r⟩

theorem EncNet.scales_of_fits {d : ℕ} {F : ℕ → Factors}
    (hs : PolyCost (fun i => CDT.shift (Noise.params (EncNet.config (P i) (F i)))) d) :
    EncNet.Scales P F d := by
  have d := dimensions H
  exact ⟨d.n.weaken (Nat.zero_le _),d.limbs.weaken (Nat.zero_le _),d.left.weaken (Nat.zero_le _),
    d.tau.weaken (Nat.zero_le _),d.ell.weaken (Nat.zero_le _),d.helpers.weaken (Nat.zero_le _),
    d.companions.weaken (Nat.zero_le _),d.alphabet.weaken (Nat.zero_le _),hs⟩

theorem EncNet.linear_of_fits {F : ℕ → Factors}
    (hs : PolyCost (fun i => CDT.shift (Noise.params (EncNet.config (P i) (F i)))) 1) :
    EncNet.Linear P F := EncNet.scales_of_fits H hs

end
end ExpLUTSaved
