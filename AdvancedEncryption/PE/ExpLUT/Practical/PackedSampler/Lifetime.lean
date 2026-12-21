import PE.ExpLUT.Practical.PackedSampler.Base
import PE.ExpLUT.Practical.PackedEval.Limits

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedEval (peakBlocks blockBytes)
abbrev poly := L*N
abbrev blocksBytes (n : ℕ) := n*blockBytes
abbrev ints (n : ℕ) := n*N*8
abbrev twoTowers (n : ℕ) := n*2*N*4

/-- A byte-level allocation tree. A frame stays live while its children
run. Siblings execute in order with release between them. Repetitions,
early returns and branches use any subset of the ordered children. -/
inductive Life where
  | frame (count width : ℕ) (body : Life)
  | seq (a b : Life)
  | done


def Life.peak : Life → ℕ
  | .done => 0
  | .frame n w body => n*w+body.peak
  | .seq a b => max a.peak b.peak

def Life.valid : Life → Prop
  | .done => True
  | .frame n w body => 0<n ∧ 0<w ∧ body.valid
  | .seq a b => a.valid ∧ b.valid

def Life.guarded : Life → ℕ → Prop
  | .done,live => live≤PackedEval.cap
  | .frame n w body,live =>
    live≤PackedEval.cap ∧ 0<n ∧ 0<w ∧ n≤(PackedEval.cap-live)/w ∧ body.guarded (live+n*w)
  | .seq a b,live => a.guarded live ∧ b.guarded live

theorem Life.fits (plan : Life) (live : ℕ) (ok : plan.valid) (h : live+plan.peak≤PackedEval.cap) :
    plan.guarded live := by
  induction plan generalizing live with
  | done => exact h
  | frame n w body ih =>
    obtain ⟨hn,hw,hb⟩ := ok
    rw [peak] at h
    exact ⟨by omega,hn,hw,(Nat.le_div_iff_mul_le hw).mpr (by omega),
      ih _ hb (by omega)⟩
  | seq a b ia ib =>
    rw [peak] at h
    exact ⟨ia _ ok.1 (by omega),ib _ ok.2 (by omega)⟩

def block (n : ℕ) := Life.frame (n*poly) 4
def signed (n : ℕ) := Life.frame (n*N) 8
def lift (n : ℕ) := Life.frame (n*2*N) 4

/-- Four shared secrets cover every prefix of four Enc calls. Copies
of a Cipher keep the same allocation. -/
abbrev secrets := blocksBytes 8
def setupPlan := block M <| block K <|
  Life.seq (signed K (block K .done)) (block 2 (block 1 .done))

def encPlan := block 2 (signed 1 .done)
def extensionPlan (c : ℕ) :=
  block (c*60) <| block 60 <| block 60 <|
    Life.seq (block 60 (signed 60 .done)) (.seq (signed 60 .done) (block 1 .done))

def imagePlan := signed W <| signed K <| block 1 <| block W <| lift K <| lift M .done
def keyFrames (tail : Life) :=
  block 120 <| block W <| block K <| block 2 <| block 256 <| block 1 tail

def keyPlan := Life.seq
  (block 60 (.seq (signed 60 .done) (keyFrames (extensionPlan 1))))
  (keyFrames (lift (M*K) (.seq (signed K .done) imagePlan)))

def decPlan (n : ℕ) :=
  block ((2+n)*60) <| block (n*W) <| block (n*K) <| block 2 <| block 2 <|
    block K <| block n <| block 1 <|
      Life.seq (block 2 (signed 1 .done))
        (block W (signed W (extensionPlan n)))

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
