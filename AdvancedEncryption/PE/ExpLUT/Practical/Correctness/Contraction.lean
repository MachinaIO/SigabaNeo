import PE.ExpLUT.Practical.Correctness.Evaluation

/-! Contraction of the extended key system against the orbit of the
encryption secret. Each helper has a positive and a negative term.
The second is selected by group multiplication modulo the full order. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def secretRow (p : Params) (s : RingOf p) (i : Fin p.W) : RingOf p :=
  aut p.n (group p i) s

def contract (p : Params) (s : RingOf p) (v : Fin p.W → R p) : RingOf p :=
  ∑ i, secretRow p s i * pol (v i)

theorem contract_sub (p : Params) (s : RingOf p) (u v : Fin p.W → R p) :
    contract p s (fun i => u i - v i) = contract p s u - contract p s v := by
  simp only [contract, pol_sub, mul_sub, Finset.sum_sub_distrib]

theorem contract_single (p : Params) (s : RingOf p) {a : ℕ} (ha : a < p.W) (v : ℕ → R p) :
    contract p s (fun i => if i.val = a then v i else 0) =
      aut p.n (group p a) s * pol (v a) := by
  rw [contract, Finset.sum_eq_single (⟨a,ha⟩ : Fin p.W)]
  · simp only [ite_true, secretRow]
  · intro i _ h
    have hi : i.val ≠ a := fun eq => h (Fin.ext eq)
    rw [ite_eq_right hi, pol_zero, mul_zero]
  · simp

theorem contract_const (p : Params) (s : RingOf p) {a : ℕ} (ha : a < p.W) (v : R p) :
    contract p s (fun i => if i.val = a then v else 0) = aut p.n (group p a) s * pol v :=
  contract_single p s ha fun _ => v

theorem contract_shift (h : p.AlgOK) (s : RingOf p) (a : ℕ) {k : ℕ}
    (hk : k ∈ p.helperIndices) (v : R p) :
    contract p s (fun i => if group p i = group p a * k % (2*p.n) then v else 0) =
      aut p.n (group p a) (aut p.n k s) * pol v := by
  obtain ⟨e,_,rfl⟩ := helper_exp hk
  have ht := Nat.mod_lt (a+e) (W_pos h)
  have hi (i : Fin p.W) : group p i = group p a * group p e % (2*p.n) ↔
      i.val = (a+e)%p.W := by
    rw [← group_add, ← group_mod h (a+e)]
    exact ⟨group_inj h i.isLt ht, fun eq => congrArg (group p) eq⟩
  simp_rw [hi]
  rw [contract_const p s ht, group_mod h, group_composed h]

def helperColumn (P : Compact.Public p) (a k j : ℕ) (i : Fin p.W) : R p :=
  (if i.val = a then autCoeffs p.n (group p a) (P.H k 0 j) else 0) -
    (if group p i = group p a * k % (2*p.n) then gad p 0 j else 0)

theorem helper_contraction (h : p.AlgOK) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (he : Fresh E) {k a j : ℕ}
    (hk : k ∈ p.helperIndices) (ha : a < p.W) (hj : j < m p) :
    let C := encrypt K x b s E
    cnorm (pol (autCoeffs p.n (group p a) (atD C.2.2.2.1 (base p k j) -
        (toPublic K).H k 1 j) + gad p 1 j) -
      contract p (S p s) (helperColumn (toPublic K) a k j)) ≤ p.errorCutoff := by
  have hh := helper_enc K x b s E he hk j hj
  rw [← cnorm_aut (Extension.group_coprime h a)] at hh
  dsimp only
  unfold helperColumn
  rw [contract_sub, contract_const p _ ha, contract_shift h _ _ hk]
  have ho := GeneratedKey.group_odd h a
  refine le_trans (le_of_eq (congrArg cnorm ?_)) hh
  simp only [error, form, helperPair, pol_add, pol_sub, pol_aut, one_mul, msg,
    aut_add, act_sub ho, aut_mul ho, aut_gad]
  ring

theorem helper_layout (h : p.AlgOK) {j : ℕ}
    (hj : j < p.W*p.helperIndices.length*m p) :
    let L := p.helperIndices.length
    let k := p.helperIndices[j/m p%L]?.getD 1
    k ∈ p.helperIndices ∧ j/(L*m p) < p.W ∧
      base p k (j%m p) = j%(L*m p) := by
  have hp := m_pos h
  rw [Nat.mul_assoc] at hj
  have hl : 0 < p.helperIndices.length*m p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hm := Nat.mod_lt (j/m p) (Nat.pos_of_mul_pos_right hl)
  dsimp only
  rw [List.getElem?_eq_getElem hm, Option.getD_some]
  refine ⟨List.getElem_mem hm, (Nat.div_lt_iff_lt_mul hl).mpr hj, ?_⟩
  rw [base, (helpers_nodup h).idxOf_getElem _ hm, Nat.mul_comm p.helperIndices.length,
    Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

theorem helper_row (h : p.AlgOK) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (he : Fresh E) {j : ℕ}
    (hj : j < p.W*p.helperIndices.length*m p) :
    let C := encrypt K x b s E
    let L := p.helperIndices.length
    let k := p.helperIndices[j/m p%L]?.getD 1
    let a := j/(L*m p)
    cnorm (pol (autCoeffs p.n (group p a)
        (atD C.2.2.2.1 (j%(L*m p)) - atD (K.2.2.2.1 1) (j%(L*m p))) + gad p 1 (j%m p)) -
      contract p (S p s) (helperColumn (toPublic K) a k (j%m p))) ≤ p.errorCutoff := by
  obtain ⟨hk,ha,hb⟩ := helper_layout h hj
  have hh := helper_contraction h K x b s E he hk ha (Nat.mod_lt j (m_pos h))
  dsimp only [toPublic] at hh
  rw [hb] at hh
  exact hh

#print axioms contract_shift
#print axioms helper_row
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
