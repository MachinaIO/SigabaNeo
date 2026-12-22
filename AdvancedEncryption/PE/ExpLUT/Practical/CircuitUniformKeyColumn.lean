import PE.ExpLUT.Practical.CircuitUniformKeyPerturb

/-! Full fixed-tape preimage sampler, including the legal rejection path.
The row, syndrome, triangular gadget and stack are all computed from wires. -/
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
def InputW (p : Params) (G : Ctx S) (A : S → Input p) :=
  Vec p.mBar (Narrow p) G (fun t => (A t).a) ×'
  TrapW p G (fun t => (A t).T) ×' Narrow p G (fun t => (A t).u)
def sinput : Stable (S := S) (InputW p) :=
  fun _ _ e _ w => ⟨sv _ (sv _ sz) e w.1,sv _ (sv _ (sv _ sz)) e w.2.1,sv _ sz e w.2.2⟩

variable {B : S → Column p}
def zeroMul (p : Params) := 0+0+timesP p
def rightCost (p : Params) := 0+sumP p p.mBar (zeroMul p)+subP p
def rowCost (p : Params) :=
  sumP p p.mBar (zeroMul p)+sumP p p.tau (rightCost p+0+timesP p)+plusP p
def syndromeCost (p : Params) := 0+rowCost p+subP p
def stackCost (p : Params) := p.mBar*(0+sumP p p.tau (zeroMul p)+plusP p)+p.tau*(0+0+plusP p)
def finalCost (p : Params) (k : ℕ) := digitsCost p k (transcriptWidth p k)+stackCost p
def columnCost (p : Params) (k : ℕ) :=
  perturbCost p k+(syndromeCost p+(stepsCost p k+finalCost p k))+1

include h
def rightNet (a : InputW p G A) (j : Fin p.tau) :
    PolyPlan G (rightCost p) (fun t => right (A t) j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold right
  apply pSub h.qBits (constant _)
  apply pSum h
  intro i
  exact pMul h.qBits (available (a.1 i)) (available (a.2.1 i j))

def syndromeNet (a : InputW p G A) (b : Col p G B) :
    PolyPlan G (syndromeCost p) (fun t => syndrome (A t) (B t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold syndrome PreimageSampling.row
  apply pSub h.qBits (available a.2.2)
  apply pAdd h.qBits
  · apply pSum h
    intro i
    exact pMul h.qBits (available (a.1 i)) (available (b.1 i))
  apply pSum h
  intro j
  exact pMul h.qBits (rightNet h a j) (available (b.2 j))

def stackNet {X : S → Digits p} (a : InputW p G A) (b : Col p G B)
    (d : Vec p.tau (Narrow p) G X) :
    Calc G (stackCost p) (Col p) (fun t => B t + stack (A t).T (X t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  have left : Calc G (p.mBar*(0+sumP p p.tau (zeroMul p)+plusP p)) (Vec p.mBar (Narrow p))
      (fun t => (B t + stack (A t).T (X t)).1) := by
    apply Calc.vec (sv _ sz)
    intro i
    simp only [Prod.fst_add,Pi.add_apply,stack]
    apply pAdd h.qBits (available (b.1 i))
    apply pSum h
    intro j
    exact pMul h.qBits (available (a.2.1 i j)) (available (d j))
  have low : Calc G (p.tau*(0+0+plusP p)) (Vec p.tau (Narrow p))
      (fun t => (B t + stack (A t).T (X t)).2) :=
    Calc.vec (sv _ sz) fun j => pAdd h.qBits (available (b.2 j)) (available (d j))
  exact left.both low (sv _ (sv _ sz))

include L W z
def preimageNet (a : InputW p G A) (d : Bits G (columnBits p) c) :
    Build G (columnCost p k) (Col p) (fun t =>
      (FiniteSampler.column (A t) J.profile (BlockSampler.generated J.profile f z)).read (c t)) := by
  have len : seedLen p+roundLen p+FiniteSampler.width*(GPV.schedule p).length =
      columnBits p := by
    simp only [seedLen,roundLen,columnBits,db,Coordinate,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,GPV.schedule_length h.alg,Params.mB]
    ring
  have szp (t : S) : (FiniteSampler.perturb (BlockSampler.generated J.profile f z)
      (scheme (A t) J.profile)).size = seedLen p+roundLen p := by
    simp only [FiniteSampler.perturb,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
      FiniteSampler.Draw.rows,scheme,seedLen,roundLen]
    exact congrArg (fun n => n*FiniteSampler.width + Fintype.card (Coordinate p)*FiniteSampler.width)
      (Fintype.card_fin (p.mB*p.n))
  simp only [FiniteSampler.column,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
    FiniteSampler.Draw.map,Function.comp_apply,szp]
  apply Build.bind (perturbNet h L z a.2.1 (takeBits d (by omega))) scol
  intro D e y b
  obtain ⟨_,r,s⟩ := syndromeNet h (sinput e a) b D (Sub.refl _)
  apply before r
  apply mapBuild (transcriptNet h L W z s ((dropBits d len).up (e.trans r.sub)))
  intro E l u w
  obtain ⟨_,q,v⟩ := digitsNet h L W (sv _ sz l s) w J.profile.ok E (Sub.refl _)
  have g := (r.sub.trans l).trans q.sub
  obtain ⟨_,o,j⟩ := stackNet h (sinput (e.trans g) a) (scol g b) v _ (Sub.refl _)
  exact ⟨_,q.seq o,j⟩

end
end ExpLUTSaved.Uniform.KeyNet
