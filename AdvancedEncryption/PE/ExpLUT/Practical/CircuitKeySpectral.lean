import PE.ExpLUT.Practical.CircuitKeyProfile

/-! Gate-level spectral embedding, covariance assembly and LDL. All
trapdoor entries come from the encoded master key, even on invalid keys. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FixedPoint
open scoped ComplexConjugate
variable {a b : S → ℝ} {x y : S → ℂ}
open SpectralSampler PreimageSampling
variable {p : Params} {P : Profile p}

abbrev TrapW (p : Params) := Vec p.mBar (Vec p.tau (Narrow (S := S) p))
abbrev SeedW (P : Profile p) : Ctx S → (S → Seeds P) → Prop :=
  Vec (p.mB*p.n) Z

variable {A : S → Input p} {X : S → Seeds P}

section
variable (L : Static P k)

def valWidth (k : ℕ) := 64+(k+1)
def embWidth (p : Params) (k : ℕ) := k+valWidth k+p.n
def embCost (p : Params) (k : ℕ) := sumC p.n (k+valWidth k)
  (0+fromMod k+scaleC k (valWidth k))

include L
theorem embedNet {v : S → Fin p.n → ℝ}
    (w : ∀ i, RP G (fromMod k) (valWidth k) (fun t => v t i)) (j : Fin p.n) :
    CP G (embCost p k) (embWidth p k) (fun t => embed P (v t) j) := by
  simp only [SpectralSampler.embed,L.precision]
  apply cSum
  intro i
  exact cScale (cv (rotNet L j i)) (w i)

theorem blockNet (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T))
    (j : Fin p.n) (l : Fin p.tau) (a : Fin p.mBar) :
    CP G (embCost p k) (embWidth p k) (fun t => block (A t) P j l a) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have q : p.q ≤ 2^k := h.qBits.trans (Nat.pow_le_pow_right (by decide) L.modulus)
  unfold block
  apply embedNet L
  intro i
  apply realIP (iLeft (centerI q (w a l i)) 64)
  intro t
  simp only [decode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem whiteNet (x : SeedW P G X) (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (embCost p k) (embWidth p k) (fun t => white P (X t) i j) := by
  unfold white
  apply embedNet L
  intro l
  apply realIP (extendI (iLeft (centerI L.seed (x (index i l))) 16)
    (by unfold valWidth; omega))
  intro t
  rw [L.grid]
  unfold decode
  push_cast
  ring

def blk (_P : Profile p) (k : ℕ) (G : Ctx S) (B : S → Fin p.tau → Fin p.mBar → ℂ) :=
  Vec p.tau (Vec p.mBar (C (embWidth p k))) G B

def prodWidth (p : Params) (k : ℕ) := embWidth p k+embWidth p k+1
def covWidth (p : Params) (k : ℕ) := prodWidth p k+p.tau
def covCost (p : Params) (k : ℕ) := sumC p.tau (prodWidth p k)
  (0+0+timesC (embWidth p k) (embWidth p k))
def matWidth (p : Params) (k : ℕ) := max k (covWidth p k+k)+1
def matCost (p : Params) (k : ℕ) := 0+(covCost p k+0+scaleC (covWidth p k) k)+
  addC k (covWidth p k+k)

theorem assembledNet {T : S → Trap p} (j : Fin p.n)
    (w : blk P k G (fun t => block ⟨0,T t,0⟩ P j)) (a b : Fin p.mBar) :
    CP G (matCost p k) (matWidth p k) (fun t => assembled P (T t) j a b) := by
  let M (t : S) (i l : Fin p.mBar) :=
    (if i = l then (base P : ℂ) else 0) -
    LDL.roundC 64 ((∑ r, LDL.times 64 (block ⟨0,T t,0⟩ P j r i)
      (conj (block ⟨0,T t,0⟩ P j r l))) * alpha P)
  have body (i l : Fin p.mBar) : CP G (matCost p k) (matWidth p k) (fun t => M t i l) := by
    have diag : C k G (fun _ => if i = l then (base P : ℂ) else 0) := by
      split
      · exact ⟨rStatic (gridBase L.precision) (L.coeff _ (by simp)),rwZero⟩
      exact cZero
    have al := rStatic (G := G) (gridAlpha L.precision) (L.coeff _ (by simp))
    unfold M
    apply cSub (cv diag)
    apply cScale _ (rv al)
    apply cSum
    intro r
    exact cTimes (cv (w r i)) (adjC (cv (w r l)))
  change CP _ _ _ (fun t => LDL.mirror (M t) a b)
  by_cases e : a = b
  · simp only [LDL.mirror,ite_eq_left e]
    exact diagC (body a b)
  by_cases l : b < a
  · simp only [LDL.mirror,ite_eq_right e,ite_eq_left l]
    exact body a b
  simp only [LDL.mirror,ite_eq_right e,ite_eq_right l]
  exact adjC (body b a)

end

variable (L : Limits P k)
include L
def offlineCost (p : Params) (k : ℕ) :=
  p.tau*(p.mBar*embCost p k)+p.mBar*(p.mBar*matCost p k)+factorCost k p.mBar

theorem offlineNet (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T)) (j : Fin p.n) :
    ∃ H, Plan G H (offlineCost p k) ∧
      Factors p.mBar k H (fun t => offline (A t) P j) := by
  obtain ⟨_,r,b⟩ := vector (sv _ sc) (x := fun t => block (A t) P j)
    (fun i => Calc.vec sc (fun a => blockNet L.toStatic h w j i a))
  obtain ⟨_,s,a⟩ := vector (sv _ sc) (x := fun t => assembled P (A t).T j)
    (fun i => Calc.vec sc (fun a => assembledNet L.toStatic j b i a))
  obtain ⟨_,d,f⟩ := factorNet (A := fun t => assembled P (A t).T j)
    (Nat.le_trans (by decide) L.one) a (fun t => L.trail _ _)
  refine ⟨_,(r.seq s).seq d,?_⟩
  simp only [offline,L.precision]
  exact f

end
end ExpLUTSaved.KeyNet
