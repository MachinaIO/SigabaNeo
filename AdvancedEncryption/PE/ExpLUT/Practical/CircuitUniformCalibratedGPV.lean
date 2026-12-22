import PE.ExpLUT.Practical.CircuitUniformScaleFee
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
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
variable {p : Params} {J : InputData p} {D : S → Setting J}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)

include h L W
def eventNet (bank : Wires k G D) (v : Narrow p G V) (w : DrawW p m G Y) (e : GPV.Event p)
    (d : Bits G FiniteSampler.width c) :
    Build G (digitCostAll p J.data.bits k m) (I (outK (stepWidth p k m) k))
      (fun t => FiniteSampler.sample ((BlockSampler.generated (D t).profile (D t).bank (D t).z).gadget (V t) e (Y t)) (c t)) := by
  obtain ⟨_,r,a⟩ := gpvCenter h L W v w e G (Sub.refl _)
  have valid (t : S) : BlockSampler.IntegerTable.Valid (CDT.actual
      (vary ((D t).digit e) (GPV.center (V t) 64 e (Y t)))) := by
    rw [(D t).digit_eq]
    exact (D t).z.gadget (V t) e (Y t)
  apply before r
  refine cast ?_ (sampleAll ((bank.digit e).inc r.sub) bank.le a (d.up r.sub) valid)
  apply congrArg (Build _ _ _)
  funext t
  simp only [Setting.digit_eq]
  rfl

def stepsNet (bank : Wires k G D) (v : Narrow p G V) (w : DrawW p m G Y)
    (es : List (GPV.Event p)) (d : Bits G (FiniteSampler.width*es.length) c)
    (l : m+es.length*growth p k = n) :
    Build G (es.length*(digitCostAll p J.data.bits k n+1)) (DrawW p n)
      (fun t => (FiniteSampler.steps (BlockSampler.generated (D t).profile (D t).bank (D t).z) (V t) es (Y t)).read (c t)) := by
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
    have p1 := padBuild (eventNet h L W bank v w e (takeBits d (n := a) (by omega)))
      (digitMono le)
    simp only [FiniteSampler.steps,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
    rw [List.length_cons,Nat.succ_mul,show es.length*(digitCostAll p J.data.bits k n+1)+(digitCostAll p J.data.bits k n+1) =
      digitCostAll p J.data.bits k n+es.length*(digitCostAll p J.data.bits k n+1)+1 by omega]
    apply Build.bind p1 sd
    intro D g u a1
    rw [List.length_cons,Nat.succ_mul] at l
    exact ih (bank.inc g) (sv _ sz g v) (writeNet (sd g w) a1 e) ((dropBits d len).up g) (by omega)

def transcriptNet (bank : Wires k G D) (v : Narrow p G V)
    (d : Bits G (FiniteSampler.width*(GPV.schedule p).length) c) :
    Build G (transcriptCost p J.data.bits k) (DrawW p (transcriptWidth p k))
      (fun t => (FiniteSampler.steps (BlockSampler.generated (D t).profile (D t).bank (D t).z)
        (V t) (GPV.schedule p) ⟨0,0⟩).read (c t)) := by
  have a : DrawW p 0 G (fun _ => ⟨0,0⟩) :=
    ⟨fun _ _ => iconst 0 (by decide),fun _ _ _ => iconst 0 (by decide)⟩
  have y := stepsNet h L W bank v a (GPV.schedule p) d (n := transcriptWidth p k)
    (by rw [zero_add,GPV.schedule_length h.alg]; rfl)
  rw [GPV.schedule_length h.alg] at y
  exact y

end
end ExpLUTSaved.Uniform.Calibrated
