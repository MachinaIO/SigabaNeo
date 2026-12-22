import PE.ExpLUT.Practical.IR.SetupReads

/-! Complete Setup locality for the public rows and interleaved helper indices. -/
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

theorem setup_order (p : Params) :
    setupStart p ≤ setupAt p p.mBar ∧
    setupAt p (p.mBar) ≤ setupAt p (afterLift p) ∧
    setupAt p (afterLift p) ≤ setupAt p (afterLift p+2) ∧
    setupAt p (afterLift p+2) ≤ setupAt p (afterInit p) ∧
    setupAt p (afterInit p) ≤ setupAt p (afterHelpers p) ∧
    setupAt p (afterHelpers p) ≤ setupAt p (afterHelpers p+p.ell*m p) ∧
    setupAt p (afterHelpers p+p.ell*m p) ≤ setupAt p (afterHelpers p+p.ell*m p+4*companions p) := by
  refine ⟨Nat.le_add_right _ _,?_,?_,?_,?_,?_,?_⟩ <;> apply setup_mono <;>
    simp only [afterLift,afterInit,afterHelpers] <;> omega

theorem helper_limit {m n j r : ℕ} (hj : j < n * m) (hr : r < 2) :
    ((j/m)*2+r)*m+j%m < 2*(n*m) := by
  have pos : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have h := Nat.mod_lt j pos
  have a : j/m < n := (Nat.div_lt_iff_lt_mul pos).mpr hj
  have b : j/m*2+r < 2*n := by omega
  rw [← Nat.mul_assoc]
  exact row_end b h

theorem message_same (h : Owned p s .message w v) :
    messageDraw p w = messageDraw p v := by
  apply gather_eq
  intro j
  apply q_same h
  intro x lo hi
  obtain ⟨a,b,c,d,e,f,g⟩ := setup_order p
  have left := setup_mono p (show afterLift p ≤ afterLift p+j.val by omega)
  have right := setup_mono p (show afterLift p+j.val+1 ≤ afterLift p+2 by
    have hj := j.isLt; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem initial_same (h : Owned p s .initial w v) :
    initialDraw p w = initialDraw p v := by
  apply gather_eq
  intro r
  apply gather_eq
  intro j
  apply q_same h
  intro x lo hi
  obtain ⟨a,b,c,d,e,f,g⟩ := setup_order p
  have left := setup_mono p (show afterLift p+2 ≤ afterLift p+2+r.val*m p+j.val by omega)
  have right := setup_mono p (show afterLift p+2+r.val*m p+j.val+1 ≤ afterInit p by
    have hg := row_end r.isLt j.isLt; unfold afterInit; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega)]

theorem helper_same (h : Owned p s .helpers w v) :
    helperDraw p w = helperDraw p v := by
  apply gather_eq
  intro r
  apply gather_eq
  intro j
  apply q_same h
  intro x lo hi
  obtain ⟨a,b,c,d,e,f,g⟩ := setup_order p
  have left := setup_mono p (show afterInit p ≤ afterInit p+((j.val/m p)*2+r.val)*m p+j.val%m p by omega)
  have right := setup_mono p (show afterInit p+((j.val/m p)*2+r.val)*m p+j.val%m p+1 ≤ afterHelpers p by
    have hg := helper_limit (m:=m p) (n:=p.helperIndices.length) j.isLt r.isLt; unfold afterHelpers helpers; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem top_same (h : Owned p s .top w v) :
    topDraw p w = topDraw p v := by
  apply gather_eq
  intro j
  apply q_same h
  intro x lo hi
  obtain ⟨a,b,c,d,e,f,g⟩ := setup_order p
  have left := setup_mono p (show afterHelpers p ≤ afterHelpers p+j.val by omega)
  have right := setup_mono p (show afterHelpers p+j.val+1 ≤ afterHelpers p+p.ell*m p by
    have hg : j.val < p.ell*m p := j.isLt; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem compact_same (m' : Fits p) (h : Owned p s .compact w v) :
    compactDraw p w = compactDraw p v := by
  apply gather_eq
  intro r
  apply gather_eq
  intro j
  apply wide_same m' h
  intro x lo hi
  obtain ⟨a,b,c,d,e,f,g⟩ := setup_order p
  have left := setup_mono p (show afterHelpers p+p.ell*m p ≤ afterHelpers p+p.ell*m p+2*(r.val*companions p+j.val) by omega)
  have right := setup_mono p (show afterHelpers p+p.ell*m p+2*(r.val*companions p+j.val)+2 ≤ afterHelpers p+p.ell*m p+4*companions p by
    have hg := row_end r.isLt j.isLt; omega)
  rw [owner,setup_end,ite_eq_left (by omega),setupSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]

end
end AdvancedEncryption.ExpLUT.Practical.IR
