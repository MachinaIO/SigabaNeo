import PE.ExpLUT.Practical.CircuitUniformSetting

/-! Variable-root embedding and offline factorization. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open scoped ComplexConjugate
variable {A : S → Input p} {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)}
  {R : S → Setting J}

theorem rot_bits (L : Static J.profile k) (r : Setting J) : SpectralSampler.bits r.profile = SpectralSampler.bits J.profile :=
  r.z.precision.trans L.precision.symm
theorem rot_grid (L : Static J.profile k) (r : Setting J) : r.profile.grid = J.profile.grid := r.z.grid.trans L.grid.symm

section
variable (L : Static J.profile k)
include L
@[macro_inline] def embedR (o : Wires k G R) {v : S → Fin p.n → ℝ}
    (w : ∀ i, RP G (fromMod k) (valWidth k) (fun t => v t i)) (j : Fin p.n) :
    CP G (embCost p k) (embWidth p k) (fun t => embed (R t).profile (v t) j) := by
  simp only [SpectralSampler.embed,rot_bits L,L.precision]
  apply cSum
  intro i
  exact cScale (cv (o.root j i)) (w i)

def blockR (o : Wires k G R) (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T))
    (j : Fin p.n) (l : Fin p.tau) (a : Fin p.mBar) :
    CP G (embCost p k) (embWidth p k) (fun t => block (A t) (R t).profile j l a) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have q : p.q ≤ 2^k := h.qBits.trans (Nat.pow_le_pow_right (by decide) L.modulus)
  unfold block
  apply embedR L o
  intro i
  apply realIP (iLeft (centerI q (w a l i)) 64)
  intro t
  simp only [decode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity)]

def whiteR (o : Wires k G R) (x : SeedW J G X) (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (embCost p k) (embWidth p k) (fun t => white (R t).profile (X t) i j) := by
  unfold white
  apply embedR L o
  intro l
  apply realIP (extendI (iLeft (centerI (q := 2*J.data.seedCut+1) L.seed (x (SpectralSampler.index i l))) 16)
    (by unfold valWidth; omega))
  intro t
  rw [rot_grid L,L.grid]
  dsimp only [Setting.profile,Setting.pack,InputData.profile]
  unfold decode
  push_cast
  ring

omit L in
def assembledR (o : Wires k G R) {T : S → Trap p} (j : Fin p.n)
    (w : blk J k G (fun t => block ⟨0,T t,0⟩ (R t).profile j)) (a b : Fin p.mBar) :
    CP G (matCost p k) (matWidth p k) (fun t => assembled (R t).profile (T t) j a b) := by
  have body (i l : Fin p.mBar) : CP G (matCost p k) (matWidth p k) (fun t => (if i = l then (base (R t).profile : ℂ) else 0) -
    LDL.roundC 64 ((∑ r, LDL.times 64 (block ⟨0,T t,0⟩ (R t).profile j r i)
      (conj (block ⟨0,T t,0⟩ (R t).profile j r l))) * alpha (R t).profile)) := by
    have diag : C k G (fun t => if i = l then (base (R t).profile : ℂ) else 0) := by
      split
      · exact ⟨o.base,rwZero⟩
      exact cZero
    have al := o.alpha
    apply cSub (cv diag)
    apply cScale _ (rv al)
    apply cSum
    intro r
    exact cTimes (cv (w r i)) (adjC (cv (w r l)))
  unfold assembled LDL.assemble
  by_cases e : a = b
  · simp only [LDL.mirror,ite_eq_left e]
    simpa only [ite_eq_left e] using! diagC (body a b)
  by_cases l : b < a
  · simp only [LDL.mirror,ite_eq_right e,ite_eq_left l]
    simpa only [ite_eq_right e] using! body a b
  simp only [LDL.mirror,ite_eq_right e,ite_eq_right l]
  exact adjC (body b a)

end

variable (L : Limits J.profile k) (bounds : ∀ t, Limits (R t).profile k)
include L bounds
def offlineR (o : Wires k G R) (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T)) (j : Fin p.n) :
    Σ H, Plan G H (offlineCost p k) ×'
      Factors p.mBar k H (fun t => offline (A t) (R t).profile j) := by
  obtain ⟨_,r,b⟩ := Calc.vec (sv _ sc) (f := fun t => block (A t) (R t).profile j)
    (fun i => Calc.vec sc (fun a => blockR L.toStatic o h w j i a)) _ (Sub.refl _)
  obtain ⟨_,s,a⟩ := Calc.vec (sv _ sc) (f := fun t => assembled (R t).profile (A t).T j)
    (fun i => Calc.vec sc (fun a => assembledR (o.inc r.sub) j b i a)) _ (Sub.refl _)
  obtain ⟨_,d,f⟩ := factorNet (A := fun t => assembled (R t).profile (A t).T j)
    (Nat.le_trans (by decide) L.one) a (fun t => (bounds t).trail _ _)
  refine ⟨_,(r.seq s).seq d,?_⟩
  simp only [offline,rot_bits L.toStatic,L.precision]
  exact f

end ExpLUTSaved.Uniform.Calibrated
