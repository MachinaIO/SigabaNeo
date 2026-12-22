import PE.ExpLUT.Practical.IR.LocalReads

/-! The ternary secret and the six encryption error groups use separate bit ranges, including the noiseless profile. -/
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

theorem secret_same (h : Owned p s .ternary w v) : secretDraw p w = secretDraw p v := by
  apply gather_eq
  intro i
  have r : Same w v (i.val*ub) ub := by
    intro j hj
    have x := Nat.mul_le_mul_right ub (show i.val+1 ≤ p.n from i.isLt)
    rw [Nat.add_mul,Nat.one_mul] at x
    apply h .enc
    rw [owner,encBits,ite_eq_left (by omega),encSite,ite_eq_left (by omega)]
  rw [r.bounded]

theorem enc_end {p : Params} (nz : p.sigmaChi ≠ 0) :
    encBits p = encAt p (helpersStart p+helpers p+p.ell*m p+companions p) := by
  simp only [encBits,ite_eq_right nz,encAt,helpersStart,Nat.mul_assoc]

theorem enc_mono (p : Params) {a b : ℕ} (h : a ≤ b) :
    encAt p a ≤ encAt p b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem enc_order (p : Params) :
    p.n*ub ≤ encAt p p.mB ∧
    encAt p (p.mB) ≤ encAt p (p.mB+1) ∧
    encAt p (p.mB+1) ≤ encAt p (helpersStart p) ∧
    encAt p (helpersStart p) ≤ encAt p (helpersStart p+helpers p) ∧
    encAt p (helpersStart p+helpers p) ≤ encAt p (helpersStart p+helpers p+p.ell*m p) ∧
    encAt p (helpersStart p+helpers p+p.ell*m p) ≤ encAt p (helpersStart p+helpers p+p.ell*m p+companions p) := by
  unfold helpersStart
  refine ⟨Nat.le_add_right _ _,?_,?_,?_,?_,?_⟩ <;> apply enc_mono <;> omega

/-- A zero standard deviation returns zero without inspecting padding. -/
theorem err_same {o : Op} (h : Owned p s o w v) {i : ℕ} (q : ℕ)
    (loc : ∀ x, encAt p i ≤ x → x < encAt p (i+1) → p.sigmaChi ≠ 0 →
      owner p s .enc x = some o) :
    errorAt p w q i = errorAt p v q i := by
  apply noise_same
  intro nz j hj
  apply h .enc
  apply loc
  · rw [encAt,← Nat.mul_assoc]
    omega
  · rw [encAt,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc]
    omega
  · exact nz

theorem errA_same (h : Owned p s .errA w v) :
    (gather fun j : Fin p.mB => errorAt p w p.Q j.val) =
    (gather fun j : Fin p.mB => errorAt p v p.Q j.val) := by
  apply gather_eq
  intro j
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left : p.n*ub ≤ encAt p j.val := Nat.le_add_right _ _
  have right := enc_mono p (show j.val+1 ≤ p.mB by
    have h' := j.isLt; omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_left (by omega)]

theorem errMsg_same (h : Owned p s .errMsg w v) :
    errorAt p w p.q p.mB =
    errorAt p v p.q p.mB := by
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left := enc_mono p (show p.mB ≤ p.mB by omega)
  have right := enc_mono p (show p.mB+1 ≤ p.mB+1 by
    omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem errInit_same (h : Owned p s .errInit w v) :
    errorsAt p w p.q (p.mB+1) (m p) =
    errorsAt p v p.q (p.mB+1) (m p) := by
  apply gather_eq
  intro j
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left := enc_mono p (show p.mB+1 ≤ p.mB+1+j.val by omega)
  have right := enc_mono p (show p.mB+1+j.val+1 ≤ helpersStart p by
    have h' := j.isLt; unfold helpersStart; omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem errH_same (h : Owned p s .errH w v) :
    errorsAt p w p.q (helpersStart p) (helpers p) =
    errorsAt p v p.q (helpersStart p) (helpers p) := by
  apply gather_eq
  intro j
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left := enc_mono p (show helpersStart p ≤ helpersStart p+j.val by omega)
  have right := enc_mono p (show helpersStart p+j.val+1 ≤ helpersStart p+helpers p by
    have h' := j.isLt; omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem errTop_same (h : Owned p s .errTop w v) :
    errorsAt p w p.q (helpersStart p+helpers p) (p.ell*m p) =
    errorsAt p v p.q (helpersStart p+helpers p) (p.ell*m p) := by
  apply gather_eq
  intro j
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left := enc_mono p (show helpersStart p+helpers p ≤ helpersStart p+helpers p+j.val by omega)
  have right := enc_mono p (show helpersStart p+helpers p+j.val+1 ≤ helpersStart p+helpers p+p.ell*m p by
    have h' := j.isLt; omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega)]

theorem errCompact_same (h : Owned p s .errCompact w v) :
    errorsAt p w p.Q (helpersStart p+helpers p+p.ell*m p) (companions p) =
    errorsAt p v p.Q (helpersStart p+helpers p+p.ell*m p) (companions p) := by
  apply gather_eq
  intro j
  apply err_same h
  intro x lo hi nz
  obtain ⟨a,b,c,d,e,f⟩ := enc_order p
  have left := enc_mono p (show helpersStart p+helpers p+p.ell*m p ≤ helpersStart p+helpers p+p.ell*m p+j.val by omega)
  have right := enc_mono p (show helpersStart p+helpers p+p.ell*m p+j.val+1 ≤ helpersStart p+helpers p+p.ell*m p+companions p by
    have h' := j.isLt; omega)
  rw [owner,enc_end nz,ite_eq_left (by omega),encSite,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]

end
end AdvancedEncryption.ExpLUT.Practical.IR
