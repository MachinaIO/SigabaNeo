import PE.ExpLUT.Practical.CircuitUniformFactorStages
/-! Sequential gadget sampling with a variable bank. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open ExpLUTSaved.Uniform.KeyNet
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {Wgt : S → BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : ∀ t, BlockSampler.Initialized J.profile (Wgt t))

include h L W z
def eventNet (bank : Bank G Wgt) (v : Narrow p G V) (w : DrawW p m G Y) (e : GPV.Event p)
    (d : Bits G FiniteSampler.width c) :
    Build G (oneCost p k m) (I (outK (stepWidth p k m) k))
      (fun t => FiniteSampler.sample ((BlockSampler.generated J.profile (Wgt t) (z t)).gadget (V t) e (Y t)) (c t)) := by
  obtain ⟨_,r,a⟩ := gpvCenter h L W v w e G (Sub.refl _)
  have gen (sigma : ℕ) (eq : sigma = BlockSampler.gadgetSigma J.profile e) :
      Build G (oneCost p k m) (I (outK (stepWidth p k m) k))
        (fun t => FiniteSampler.sample ((BlockSampler.generated J.profile (Wgt t) (z t)).gadget (V t) e (Y t)) (c t)) := by
    let B : CDT.Params := ⟨0,sigma,FinitePE.factors⟩
    have l : CDT.shift B ≤ k := by rw [show B = ⟨0,BlockSampler.gadgetSigma J.profile e,FinitePE.factors⟩ by simp [B,eq]]; exact L.digit e
    have valid (t : S) : BlockSampler.IntegerTable.Valid (CDT.actual (vary (withFactors B (Wgt t)) (GPV.center (V t) 64 e (Y t)))) := by
      dsimp only [B]
      rw [eq]
      exact (z t).gadget (V t) e (Y t)
    have u := before r (Variable.sampleNet B (bank.inc r.sub) l a (d.up r.sub) valid)
    refine cast ?_ u
    dsimp only [B]
    subst sigma
    rfl
  exact gen (J.data.digitSigma e) (J.cert.digit e)

def stepsNet (bank : Bank G Wgt) (v : Narrow p G V) (w : DrawW p m G Y)
    (es : List (GPV.Event p)) (d : Bits G (FiniteSampler.width*es.length) c)
    (l : m+es.length*growth p k = n) :
    Build G (es.length*(oneCost p k n+1)) (DrawW p n)
      (fun t => (FiniteSampler.steps (BlockSampler.generated J.profile (Wgt t) (z t)) (V t) es (Y t)).read (c t)) := by
  induction es generalizing G m Y c with
  | nil =>
    simp only [List.length_nil,zero_mul,add_zero] at l
    subst n
    exact Build.ret w
  | cons e es ih =>
    let a := FiniteSampler.width
    let b := a*es.length
    have len : a+b = FiniteSampler.width*(e::es).length := by
      rw [List.length_cons,Nat.mul_succ]; exact Nat.add_comm _ _
    have le : m ≤ n := by omega
    have p1 := padBuild (eventNet h L W z bank v w e (takeBits d (n := a) (by omega)))
      (oneMono le)
    simp only [FiniteSampler.steps,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
    rw [List.length_cons,Nat.succ_mul,show es.length*(oneCost p k n+1)+(oneCost p k n+1) =
      oneCost p k n+es.length*(oneCost p k n+1)+1 by omega]
    apply Build.bind p1 sd
    intro D g u a1
    rw [List.length_cons,Nat.succ_mul] at l
    exact ih (bank.inc g) (sv _ sz g v) (writeNet (sd g w) a1 e) ((dropBits d len).up g) (by omega)

def transcriptNet (bank : Bank G Wgt) (v : Narrow p G V)
    (d : Bits G (FiniteSampler.width*(GPV.schedule p).length) c) :
    Build G (stepsCost p k) (DrawW p (transcriptWidth p k))
      (fun t => (FiniteSampler.steps (BlockSampler.generated J.profile (Wgt t) (z t))
        (V t) (GPV.schedule p) ⟨0,0⟩).read (c t)) := by
  have a : DrawW p 0 G (fun _ => ⟨0,0⟩) :=
    ⟨fun _ _ => iconst 0 (by decide),fun _ _ _ => iconst 0 (by decide)⟩
  have y := stepsNet h L W z bank v a (GPV.schedule p) d (n := transcriptWidth p k)
    (by rw [zero_add,GPV.schedule_length h.alg]; rfl)
  rw [GPV.schedule_length h.alg] at y
  exact y

end
end ExpLUTSaved.Uniform.Variable
