import PE.ExpLUT.Practical.Correctness.Foundation

/-! Transfer the compact ciphertext relation through both compression
operations. All integer errors are lifted from actual generated residues.
The same bound applies to every companion, including the nonzero mask. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def dcBound (p : Params) :=
  (2*p.q*p.errorCutoff + p.n*p.p + 2*p.p) / (2*p.p)

def liftZ {n m : ℕ} (v : Poly n m) : Dc.Vec n := fun i => (v i).valMinAbs

theorem lift_reduce {n m : ℕ} (v : Poly n m) : Dc.reduce m (liftZ v) = v :=
  funext fun _ => ZMod.coe_valMinAbs _

theorem lift_abs {n m C : ℕ} (v : Poly n m) (h : cnorm (pol v) ≤ C) (i : Fin n) :
    |liftZ v i| ≤ (C:ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (pol_bound _).mp h i

theorem lift_small (s : Big p) (h : cnorm (pol s) ≤ 1) (i : Fin p.n) :
    |liftZ s i| ≤ 1 := by simpa only [Nat.cast_one] using lift_abs s h i

theorem decompressed_bound (H : Fits p) (e : Dc.Vec p.n)
    (he : ∀ i, 2*(p.p:ℤ)*|e i| ≤ 2*(p.q:ℤ)*p.errorCutoff + (p.n:ℤ)*1*p.p + 2*p.p) :
    cnorm (pol (Dc.reduce p.q e)) ≤ dcBound p := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  refine (pol_bound _).mpr fun i => (zabs_intCast_le _).trans ?_
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Dc.odd_product p H.alg.2.1).pos)).mpr
  rw [Nat.mul_comm]
  have h := he i
  rw [← Int.natCast_natAbs, mul_one] at h
  exact_mod_cast h

theorem down_of_reduce (H : Fits p) (x : Dc.Vec p.n) :
    down p (Dc.reduce p.Q x) = Dc.reduce p.q (Dc.expand (Dc.nearest p.p) 1 x) := by
  funext i
  rw [Dc.down_lift p (Dc.odd_product p H.alg.2.1) H.hQ _ i (x i) rfl]
  simp [Dc.reduce, Dc.expand, Dc.dc]

theorem pol_row (m : ℕ) (s a b : Dc.Vec p.n) :
    pol (Dc.reduce m (Dc.row s a b)) =
    pol (Dc.reduce m s) * pol (Dc.reduce m a) + pol (Dc.reduce m b) := by
  rw [Dc.reduce_row, pol_add, pol_mul]

theorem down_error (H : Fits p) (s a b e : Big p)
    (hs : cnorm (pol s) ≤ 1) (he : cnorm (pol e) ≤ p.errorCutoff) :
    cnorm (pol (down p (negacyclicMul s a + b + e)) - pol (down p b) -
      S p s * pol (down p a)) ≤ dcBound p := by
  let z := Dc.row (liftZ s) (liftZ a) (liftZ b) + liftZ e
  let cut := Dc.expand (Dc.nearest p.p) 1 (n := p.n)
  let u := Dc.row (liftZ s) (cut (liftZ a)) (cut (liftZ b))
  have hz : Dc.reduce p.Q z = negacyclicMul s a + b + e := by
    have r (x y : Dc.Vec p.n) : Dc.reduce p.Q (x+y) =
        Dc.reduce p.Q x + Dc.reduce p.Q y := by funext i; simp [Dc.reduce]
    unfold z
    rw [r, Dc.reduce_row]
    simp only [lift_reduce]
  have eq : pol (down p (negacyclicMul s a + b + e)) - pol (down p b) -
      S p s * pol (down p a) = pol (Dc.reduce p.q (cut z - u)) := by
    rw [← hz, down_of_reduce H]
    have hj (v : Big p) : down p v = Dc.reduce p.q (cut (liftZ v)) := by
      simpa only [lift_reduce] using down_of_reduce H (liftZ v)
    rw [hj a, hj b, show Dc.reduce p.q (cut z - u) =
      Dc.reduce p.q (cut z) - Dc.reduce p.q u by funext i; simp [Dc.reduce], pol_sub]
    unfold u
    rw [pol_row (p := p)]
    change pol (Dc.reduce p.q (cut z)) - _ - _ =
      pol (Dc.reduce p.q (cut z)) - (S p s * _ + _)
    abel
  rw [eq]
  apply decompressed_bound H
  intro i
  have hh := Dc.bound_lift (Dc.nearest p.p) (Dc.nearest_bound (Dc.odd_product p H.alg.2.1))
    (liftZ s) (liftZ a) (liftZ b) 0 0 (liftZ e) 1 1 p.errorCutoff
    (q := p.q) (by rw [abs_one]; exact_mod_cast Nat.succ_le_of_lt H.hq)
    (lift_small s hs) (lift_abs e he) i
  simpa only [smul_zero, sub_zero, one_mul, z, u, cut, Dc.expand, Pi.sub_apply,
    Pi.add_apply] using hh

def g (p : Params) (d : ℕ) :=
  algebraMap (ZMod p.q) (RingOf p) (crtWeight p d)

theorem compact_error (H : Fits p) (s a b e c : Big p) (x y : Dc.Vec p.n)
    (hs : cnorm (pol s) ≤ 1) (he : cnorm (pol e) ≤ p.errorCutoff)
    (hc : c = negacyclicMul s (a - (p.p : ZMod p.Q) • Dc.reduce p.Q x) +
      (b - (p.p : ZMod p.Q) • Dc.reduce p.Q y) + e) (d : ℕ) :
    cnorm (pol (dc p c d) - (S p s * pol (dc p a d) + pol (dc p b d)) +
      g p d * (S p s * pol (Dc.reduce p.q x) + pol (Dc.reduce p.q y))) ≤ dcBound p := by
  obtain ⟨e',eq,hb⟩ := Dc.lemma12 p H.alg.2.1 (liftZ s) x y (liftZ e) a b c 1 p.errorCutoff
    (lift_small s hs) (lift_abs e he) (by simpa only [lift_reduce] using hc) d
  rw [eq, pol_add, pol_add, pol_mul, pol_sub, pol_sub, pol_smul, pol_smul]
  change cnorm (S p s * (pol (dc p a d) - g p d * pol (Dc.reduce p.q x)) +
    (pol (dc p b d) - g p d * pol (Dc.reduce p.q y)) +
    pol (Dc.reduce p.q e') - _ + _) ≤ _
  refine le_trans (le_of_eq (congrArg cnorm ?_)) (decompressed_bound H e' hb)
  ring

theorem dc_error (H : Fits p) (s a b e : Big p)
    (hs : cnorm (pol s) ≤ 1) (he : cnorm (pol e) ≤ p.errorCutoff) (d : ℕ) :
    cnorm (pol (dc p (negacyclicMul s a + b + e) d) - pol (dc p b d) -
      S p s * pol (dc p a d)) ≤ dcBound p := by
  have hz (q : ℕ) : Dc.reduce q (0 : Dc.Vec p.n) = 0 := by funext i; simp [Dc.reduce]
  have h := compact_error H s a b e (negacyclicMul s a + b + e) 0 0 hs he
    (by simp [hz]) d
  rw [sub_sub, add_comm (pol (dc p b d))]
  simpa only [hz, pol_zero, mul_zero, add_zero] using h

#print axioms down_error
#print axioms compact_error
#print axioms dc_error
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
