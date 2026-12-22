import PE.ExpLUT.Practical.IR.LocalReads

/-! Locality of narrow and two-basis slots, trap reads and lifting. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

variable {w v : List Bool} {s : Sampling}

theorem setup_end (p : Params) :
    setupBits p = setupAt p (afterHelpers p+p.ell*m p+4*companions p) := by
  simp only [setupBits,setupAt,setupStart,setupStride,afterHelpers,afterInit,afterLift,Nat.mul_assoc]

theorem setup_mono (p : Params) {a b : ℕ} (h : a ≤ b) :
    setupAt p a ≤ setupAt p b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem q_same {o : Op} (h : Owned p s o w v) {i : ℕ}
    (loc : ∀ x, setupAt p i ≤ x → x < setupAt p (i+1) → owner p s .setup x = some o) :
    qDraw p w i = qDraw p v i := by
  apply Same.rns
  intro j hj
  apply h .setup
  have hj' : j < setupStride p := hj
  apply loc _ (Nat.le_add_right _ _)
  unfold setupAt
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem wide_same (m : Fits p) {o : Op} (h : Owned p s o w v) {i : ℕ}
    (loc : ∀ x, setupAt p i ≤ x → x < setupAt p (i+2) → owner p s .setup x = some o) :
    wideDraw p w i = wideDraw p v i := by
  apply Same.rns
  intro j hj
  simp only [primes,List.length_append,m.alg.2.1.2.1,Nat.add_mul] at hj
  have hj' : j < setupStride p + setupStride p := hj
  apply h .setup
  apply loc _ (Nat.le_add_right _ _)
  unfold setupAt
  rw [Nat.add_mul,two_mul]
  omega

/-- The region includes all 128 trials of each trap coefficient. -/
theorem trap_same (h : Owned p s .trap w v) : trapDraw p w = trapDraw p v := by
  apply gather_eq
  intro i
  apply gather_eq
  intro j
  apply noise_same
  intro _ k hk
  have ha := Nat.mul_le_mul_right (p.n * db) (row_end i.isLt j.isLt)
  rw [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc,← Nat.mul_assoc] at ha
  apply h .setup
  have hx : (i.val*p.tau+j.val)*p.n*db+k < setupStart p := by unfold setupStart; omega
  have hy : setupStart p ≤ setupBits p := by unfold setupBits setupStart; omega
  rw [owner,ite_eq_left (by omega),setupSite,ite_eq_left hx]

theorem left_same (h : Owned p s .left w v) : leftDraw p w = leftDraw p v := by
  apply gather_eq
  intro i
  apply q_same h
  intro x lo hi
  have a := setup_mono p (show i.val+1 ≤ p.mBar from i.isLt)
  have b : setupStart p ≤ setupAt p i.val := Nat.le_add_right _ _
  have c := setup_mono p (show p.mBar ≤ afterHelpers p+p.ell*m p+4*companions p by
    unfold afterHelpers afterInit afterLift; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem lift_same (fit : Fits p) (h : Owned p s .lift w v) (L : Left p) (T : Trap p) :
    anchorDraw w L T = anchorDraw v L T := by
  unfold anchorDraw
  apply gather_eq
  intro r
  apply gather_eq
  intro j
  rw [wide_same fit h]
  intro x lo hi
  have a := setup_mono p (show p.mBar ≤ p.mBar+2*(r.val*p.mB+j.val) by omega)
  have b := setup_mono p (show p.mBar+2*(r.val*p.mB+j.val)+2 ≤ afterLift p by
    have g := row_end r.isLt j.isLt; unfold afterLift; omega)
  have c := setup_mono p (show afterLift p ≤ afterHelpers p+p.ell*m p+4*companions p by
    unfold afterHelpers afterInit; omega)
  have d : setupStart p ≤ setupAt p p.mBar := Nat.le_add_right _ _
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega)]

end
end AdvancedEncryption.ExpLUT.Practical.IR
