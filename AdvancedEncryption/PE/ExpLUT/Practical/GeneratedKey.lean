import PE.ExpLUT.Practical.AnchorCutoff
import PE.ExpLUT.Practical.Decompress
import PE.ExpLUT.Practical.Radix
import SigabaNeoStd.Lattices.Automorphism.Ring

/-! Successful Setup and KeyGen give the exact coefficient equation of
the evaluated compact key system for every bounded branching program.
The proof includes the publication lift, inverse automorphisms and the
entire suffix of the key. It needs no sampler distribution hypotheses. -/
namespace AdvancedEncryption.ExpLUT.Practical.GeneratedKey
open Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open FinitePE Extension
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {p : Params}

theorem odd_p (h : p.AlgOK) : Odd p.p := by
  obtain ⟨_,⟨_,_,_,_,_,_,hm⟩,_⟩ := h
  refine List.prod_induction Odd (fun _ _ ha hb => ha.mul hb) odd_one fun l hl => ?_
  have ht := (hm l (List.mem_append_right _ hl)).2.2
  rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd l (Nat.dvd_mul_right 2 p.n), ht]

theorem lift_down (H : Fits p) (u : Big p) (x : R p) :
    down p (fun i => u i + (p.p : ZMod p.Q) * ((x i - down p u i).val : ℕ)) = x := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  let _ : NeZero p.Q := ⟨H.hQ.ne'⟩
  have hp := odd_p H.alg
  have nz : (p.p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  funext i
  let b := x i - down p u i
  rw [Dc.down_lift p hp H.hQ _ i ((u i).val + (p.p:ℤ)*b.val)
    (by simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, ZMod.natCast_zmod_val, b])]
  have he : Dc.dc p.p p.q ((u i).val + (p.p:ℤ)*b.val) =
      Dc.dc p.p p.q (u i).val + b := by
    unfold Dc.dc Dc.nearest
    rw [add_right_comm, Int.add_mul_ediv_left _ _ nz, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [he, ← Dc.down_eq_dc]
  exact add_sub_cancel _ _

theorem gather_at {ι α : Type} [Fintype ι] (f : ι → Option α) {x : ι → α}
    (h : gather f = some x) (i : ι) : f i = some (x i) := by
  unfold gather at h
  split at h
  · rename_i ht
    rw [← Option.some.inj h]
    exact (Option.some_get (ht i)).symm
  · cases h

/-- The decompressed first row is the left block and its gadget completion. -/
def Published (K : PK p) (T : Trap p) : Prop :=
  ∃ l : Left p, ∀ j : Fin p.mB, down p (K.1 0 j) =
    Fin.addCases l (right (p := p) ⟨l,T,0⟩) j

theorem setup_published (H : Fits p) (f : Factors) (w : List Bool)
    {K : PK p} {T : Trap p} (h : FinitePE.setup p f w = some (K,T)) :
    Published K T := by
  unfold FinitePE.setup at h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨A,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨init,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨helper,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨top,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨comp,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eK,eT⟩ := Prod.mk.inj (Option.some.inj h)
  subst K T
  refine ⟨l, fun j => ?_⟩
  have hv := gather_at _ (gather_at _ ha 0) j
  obtain ⟨u,_,he⟩ := Option.bind_eq_some_iff.mp hv
  change down p (A 0 j) = _
  rw [← Option.some.inj he]
  exact lift_down H u _

theorem published_row {K : PK p} {T : Trap p} (hp : Published K T)
    (F : BP p) (v : Key p) (t : Fin p.W) (x : Column p) :
    (∑ j : Fin p.mB, negacyclicMul (down p (K.1 0 j)) (Fin.addCases x.1 x.2 j)) =
      row (target K T F v t) x := by
  obtain ⟨l,hl⟩ := hp
  have he : (target K T F v t).a = l := by
    funext j
    change down p (atD (K.1 0) j.val) = _
    have hj : j.val < p.mB := by unfold Params.mB; omega
    rw [atD, dite_eq_left hj]
    change down p (K.1 0 (Fin.castAdd p.tau j)) = l j
    exact (hl (Fin.castAdd p.tau j)).trans (Fin.addCases_left j)
  have hr : right (target K T F v t) = right (p := p) ⟨l,T,0⟩ := by
    funext j
    rw [right, he]
    rfl
  rw [row, he, hr]
  simp_rw [hl]
  change (∑ j : Fin (p.mBar+p.tau), negacyclicMul
    (Fin.addCases l (right (p := p) ⟨l,T,0⟩) j) (Fin.addCases x.1 x.2 j)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem group_odd (h : p.AlgOK) (e : ℕ) : Odd (group p e) := by
  apply Nat.coprime_two_right.mp
  apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_right 2 p.n)
  rw [group, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact (Nat.Coprime.pow_left e (Extension.layout h).2.2).symm

theorem inverse_action (h : p.AlgOK) (i : Fin p.W) (x : R p) :
    autCoeffs p.n (group p i.val) (autCoeffs p.n (group p (p.W-i.val)) x) = x := by
  have eq : (group p i.val * group p (p.W-i.val)) % (2*p.n) = 1 % (2*p.n) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [group, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
    rw [← pow_add, Nat.add_sub_of_le i.isLt.le, ← Radix.order p h, pow_orderOf_eq_one]
  have he : aut p.n (group p i.val) (aut p.n (group p (p.W-i.val))
      (Negacyclic.ofCoeffs x)) = Negacyclic.ofCoeffs x := by
    rw [aut_aut (group_odd h _), ← aut_mod_two_n, eq, aut_mod_two_n, aut_one]
  exact congrArg Negacyclic.coeffs he

theorem aut_dot (h : p.AlgOK) (i : Fin p.W) (u v : Fin p.mB → R p) :
    (∑ j, negacyclicMul (autCoeffs p.n (group p i.val) (u j))
      (autCoeffs p.n (group p i.val) (v j))) =
    autCoeffs p.n (group p i.val) (∑ j, negacyclicMul (u j) (v j)) := by
  have he := congrArg Negacyclic.coeffs (aut_sum (group p i.val) Finset.univ
    (fun j => Negacyclic.ofCoeffs (u j) * Negacyclic.ofCoeffs (v j)))
  simp only [aut_mul (group_odd h _)] at he
  simp only [aut, Negacyclic.coeffs_ofCoeffs,
    Negacyclic.coeffs_mul, Negacyclic.coeffs_sum] at he
  exact he.symm

theorem anchor_matrix (h : p.AlgOK) (K : PK p) (F : BP p) (t : Fin p.W) (j : Fin p.mB) :
    (matrix K F).matrix t (anchorIndex h t j) =
      autCoeffs p.n (group p t.val) (down p (K.1 0 j)) := by
  have hl : p.W*p.mB ≤ p.keyLength - m p := by
    unfold Params.keyLength m
    rw [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb : (anchorIndex h t j).val < p.W*p.mB := anchor_index_lt t j
  change (if (anchorIndex h t j).val < p.keyLength - m p then
    (system (toPublic K)).matrix t (anchorIndex h t j) else _) = _
  rw [ite_eq_left (hb.trans_le hl)]
  simp only [system, ite_eq_left hb, anchor_div h, anchor_mod h, ite_true, toPublic]
  rw [atD, dite_eq_left j.isLt]

private theorem off_row (h : p.AlgOK) (K : PK p) (F : BP p) (t : Fin p.W)
    (k : Fin p.keyLength) (hk : k.val < p.W*p.mB) (hnot : k ∉ Set.range (anchorIndex h t)) :
    (matrix K F).matrix t k = 0 := by
  have hl : p.W*p.mB ≤ p.keyLength - m p := by
    unfold Params.keyLength m
    rw [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (by omega)
  have ne : t.val ≠ k.val / p.mB := by
    intro e
    apply hnot
    refine ⟨⟨k.val%p.mB, Nat.mod_lt _ (Extension.layout h).1⟩, Fin.ext ?_⟩
    change p.mB*t.val + k.val%p.mB = k.val
    rw [e, Nat.div_add_mod]
  simp only [matrix, ite_eq_left (hk.trans_le hl), system, ite_eq_left hk, ite_eq_right ne]

theorem anchor_sum (h : p.AlgOK) {K : PK p} {T : Trap p} (hp : Published K T)
    (F : BP p) (v : Key p) (a : Fin p.W → Column p) (t : Fin p.W) :
    (∑ j : Fin p.keyLength, if j.val < p.W*p.mB then
      negacyclicMul ((matrix K F).matrix t j) (assemble v a j) else 0) =
      autCoeffs p.n (group p t.val) (row (target K T F v t) (a t)) := by
  rw [← published_row hp]
  have hm := aut_dot h t (fun j => down p (K.1 0 j)) (Fin.addCases (a t).1 (a t).2)
  refine Eq.trans ?_ hm
  have hi : Function.Injective (anchorIndex h t) := by
    intro i j hij
    apply Fin.ext
    rw [← anchor_mod h t i, hij, anchor_mod]
  symm
  apply Fintype.sum_of_injective (anchorIndex h t) hi
  · intro k hk
    split
    · rename_i hb
      rw [off_row h K F t k hb hk, zero_negacyclicMul]
    · rfl
  · intro j
    have hb : (anchorIndex h t j).val < p.W*p.mB := anchor_index_lt t j
    rw [ite_eq_left hb, anchor_matrix, assemble_at]
    rfl

theorem assembled_valid (h : p.AlgOK) {K : PK p} {T : Trap p} (hp : Published K T)
    (F : BP p) (v : Key p) (a : Fin p.W → Column p)
    (ha : ∀ t, row (target K T F v t) (a t) = (target K T F v t).u) :
    validKey (matrix K F) (assemble v a) := by
  intro t
  let M := matrix K F
  let f := fun j : Fin p.keyLength => negacyclicMul (M.matrix t j) (assemble v a j)
  let e := fun j : Fin p.keyLength => if j.val < p.W*p.mB then (0 : R p)
    else negacyclicMul (M.matrix t j) (v j)
  have decomp (j) : f j = (if j.val < p.W*p.mB then f j else 0) + e j := by
    unfold e
    split
    · simp
    · rename_i hj
      have hn := mt (Nat.div_lt_iff_lt_mul (Extension.layout h).1).mp hj
      simp only [zero_add, f, assemble, dite_eq_right hn]
  change ∑ j, f j = M.target t
  rw [show (∑ j, f j) = (∑ j, ((if j.val < p.W*p.mB then f j else 0) + e j))
    from Finset.sum_congr rfl (fun j _ => decomp j), Finset.sum_add_distrib]
  have he := anchor_sum h hp F v a t
  rw [ha] at he
  change (∑ j, if j.val < p.W*p.mB then f j else 0) =
    autCoeffs p.n (group p t.val) (autCoeffs p.n (group p (p.W-t.val)) (M.target t - ∑ j, e j)) at he
  rw [he, inverse_action h, sub_add_cancel]

variable (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p) (F : BP p)
  {K : PK p} {T : Trap p}

theorem anchors_correct (v : Key p) (w : List Bool) {a : Fin p.W → Column p}
    (ha : (anchors H P D K T F v).read w = some a) :
    ∀ t, row (target K T F v t) (a t) = (target K T F v t).u := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  intro t
  unfold anchors FiniteSampler.Draw.rows at ha
  dsimp only at ha
  have hx := gather_at _ ha t
  exact FiniteSampler.column_exact _ P D _ (List.length_ofFn.trans (column_bits H P D _).symm) hx

def Sound (K : PK p) (F : BP p) (k : Key p) : Prop :=
  validKey (matrix K F) k ∧ (∀ j i, zabs (k j i) ≤ p.keyCutoff)

theorem checked_sound (hp : Published K T) (v : Key p) (w : List Bool) {k : Key p}
    (h : ((anchors H P D K T F v).read w).bind (checkedKey v) = some k) :
    Sound K F k := by
  obtain ⟨a,ha,hk⟩ := Option.bind_eq_some_iff.mp h
  dsimp only [checkedKey] at hk
  split at hk
  · rename_i he
    rw [← Option.some.inj hk]
    exact ⟨assembled_valid H.alg hp F v a (anchors_correct H P D F v w ha),he⟩
  · cases hk

/-- On every successful tape the generated key satisfies the complete
system, regardless of the number of retries, the trapdoor spectrum or
the probability of the tape. -/
theorem indexed_sound (f : Factors) (w u : List Bool) (a : Extension.Profile) (r : ℕ)
    (hs : FinitePE.setup p f w = some (K,T)) {k : Key p}
    (hk : key H P D F K T a r u = some k) :
    Sound K F k := by
  unfold key readKey at hk
  dsimp only at hk
  obtain ⟨v,_,he⟩ := Option.bind_eq_some_iff.mp hk
  exact checked_sound H P D F (setup_published H f w hs) (inflate p v) _ he

theorem original_sound (f : Factors) (w u : List Bool)
    (hs : FinitePE.setup p f w = some (K,T)) {k : Key p}
    (hk : FinitePE.keyGen H P f D F K T u = some k) :
    Sound K F k := by
  simp only [FinitePE.keyGen, FiniteSampler.Draw.attempt, FiniteSampler.Draw.thenRead] at hk
  obtain ⟨v,_,he⟩ := Option.bind_eq_some_iff.mp hk
  exact checked_sound H P D F (setup_published H f w hs) v _ he

#print axioms lift_down
#print axioms setup_published
#print axioms inverse_action
#print axioms assembled_valid
#print axioms indexed_sound
#print axioms original_sound
end
end AdvancedEncryption.ExpLUT.Practical.GeneratedKey
