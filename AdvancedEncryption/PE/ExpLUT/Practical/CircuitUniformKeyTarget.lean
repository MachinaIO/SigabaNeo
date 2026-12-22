import PE.ExpLUT.Practical.CircuitUniformKeyColumn

/-! Public projection, helper, companion and identity blocks of the
key system. The first block is masked in the target sum. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}

def mEntryCost (p : Params) := 0+autCost p.n (small p)+0+subP p +
    (dcP p+autCost p.n (small p))
def goalCost (p : Params) := 0+sumP p p.keyLength (mEntryCost p+0+timesP p)+subP p+
  autCost p.n (small p)
def targetCost (p : Params) := p.mBar*(0+downP p)+goalCost p

theorem layout (p : Params) :
    p.keyLength = p.W*p.mB+p.W*p.helperIndices.length*FinitePE.m p+
      p.W*p.mc*p.tau+p.W+FinitePE.m p := by
  unfold Params.keyLength FinitePE.m
  ring

include h
def entryNet (a : PublicW p G K)
    (b : Stored p G (fun t => evaluate (K t) 0 (F t)))
    (i : Fin p.W) (c : Fin p.keyLength) (z : ¬ c.val < p.W*p.mB) :
    PolyPlan G (mEntryCost p) (fun t => (matrix (K t) (F t)).matrix i c) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let j := c.val-p.W*p.mB
  let d := j-p.W*p.helperIndices.length*FinitePE.m p
  let u := d-p.W*p.mc*p.tau
  by_cases l : c.val < p.keyLength-FinitePE.m p
  · simp only [matrix,ite_eq_left l,system,← (show FinitePE.m p = 2*p.tau from rfl),ite_eq_right z]
    by_cases r : j < p.W*p.helperIndices.length*FinitePE.m p
    · unfold j at r
      simp only [ite_eq_left r]
      by_cases y : i.val = j/(p.helperIndices.length*FinitePE.m p)
      · unfold j at y
        simp only [ite_eq_left y]
        exact (pSub h.qBits (pAut h.qBits (helperKey a _ 0 _) _) (constant _)).pad
          (by unfold mEntryCost subP SetupNet.small; omega)
      unfold j at y
      simp only [ite_eq_right y]
      exact (constant _).pad (Nat.zero_le _)
    unfold j at r
    simp only [ite_eq_right r]
    by_cases s : d < p.W*p.mc*p.tau
    · unfold d j at s
      simp only [ite_eq_left s]
      by_cases y : i.val = d/(p.mc*p.tau)
      · unfold d j at y
        simp only [ite_eq_left y]
        exact (pAut h.qBits (pDc h (atDefault (a.1 0) _) _) _).pad
          (by unfold mEntryCost SetupNet.small; omega)
      unfold d j at y
      simp only [ite_eq_right y]
      exact (constant _).pad (Nat.zero_le _)
    unfold d j at s
    have y : u < p.W := by unfold u d j; have := layout p; omega
    unfold u d j at y
    simp only [ite_eq_right s,ite_eq_left y]
    exact (constant _).pad (Nat.zero_le _)
  simp only [matrix,ite_eq_right l]
  by_cases y : i.val = 0
  · simp only [ite_eq_left y]
    exact (b.top (r := 0) (j := c.val-(p.keyLength-FinitePE.m p))
      (by unfold rowsN; omega) (by unfold cols; omega)).pad (Nat.zero_le _)
  simp only [ite_eq_right y]
  exact (constant _).pad (Nat.zero_le _)

def targetNet (a : PublicW p G K) (t : TrapW p G T)
    (b : Stored p G (fun t => evaluate (K t) 0 (F t)))
    (x : Vec p.keyLength (Narrow p) G X) (i : Fin p.W) :
    Calc G (targetCost p) (InputW p) (fun s => target (K s) (T s) (F s) (X s) i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have left : Calc G (p.mBar*(0+downP p)) (Vec p.mBar (Narrow p))
      (fun s j => down p (atD ((K s).1 0) j)) :=
    Calc.vec (sv _ sz) fun j => pDown h (atDefault (a.1 0) _)
  have right : PolyPlan G (goalCost p) (fun s => (target (K s) (T s) (F s) (X s) i).u) := by
    simp only [target]
    apply pAut h.qBits
    apply pSub h.qBits
    · simp only [matrix,system]
      by_cases l : i.val = 0
      · simp only [ite_eq_left l]
        exact available (a.2.1 0)
      simp only [ite_eq_right l]
      exact constant _
    apply pSum h
    intro j
    by_cases y : j.val < p.W*p.mB
    · simp only [ite_eq_left y]
      exact (constant _).pad (Nat.zero_le _)
    simp only [ite_eq_right y]
    exact pMul h.qBits (entryNet h a b i j y) (available (x j))
  intro D e
  obtain ⟨_,r,w⟩ := left D e
  obtain ⟨_,s,v⟩ := right _ (e.trans r.sub)
  exact ⟨_,r.seq s,sv _ (sv _ sz) s.sub w,sv _ (sv _ (sv _ sz)) (e.trans (r.seq s).sub) t,v⟩

end
end ExpLUTSaved.Uniform.KeyNet
