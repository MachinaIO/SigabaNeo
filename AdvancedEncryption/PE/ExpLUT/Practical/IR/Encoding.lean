import PE.ExpLUT.Practical.IR.Agreement

/-! Typed graph to fixed-size encodings. The same stage maps drive the reference Turing machines and gate compilation. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

def inCodec (h : Fits p) : (s : ExpLUTIR.Stage) → Codec (Value p s.input)
  | .setup => unitCode
  | .keyGen => (masterCode h).pair (bpCode p)
  | .enc => (pkCode h).pair (attrCode p)
  | .dec => (decCode h).pair (bpCode p)

def outCodec (h : Fits p) : (s : ExpLUTIR.Stage) → Codec (Value p s.output)
  | .setup => masterCode h
  | .keyGen => keyCode h
  | .enc => ctCode h
  | .dec => bit

def lower (c : Config p) (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s) (execute c s)

def machine (c : Config p) : Core p where
  setup := lower c .setup
  keyGen := lower c .keyGen
  enc := lower c .enc
  dec := lower c .dec
  deterministic := rfl

/-- Decode failures and sampler aborts both leave the encoded stage
empty. This statement includes noncanonical input strings. -/
theorem raw (c : Config p) (s : ExpLUTIR.Stage) (x w : List Bool) :
    (lower c s).eval x w = (outCodec c.fit s).put
      (((inCodec c.fit s).get x).bind (fun a => execute c s a w)) := rfl

def specification (c : Config p) : Core p :=
  { FinitePE.core c.fit c.profile factors c.tables with
    keyGen := FinitePE.stage ((masterCode c.fit).pair (bpCode p)) (keyCode c.fit)
      (c.sampling.bits p) fun a w =>
        if c.allow a.1.2 then selectKey c a.2 a.1.1 a.1.2 w else none }

theorem lower_setup (c : Config p) :
    lower c .setup = (specification c).setup := by
  have h : execute c .setup = fun _ => FinitePE.setup p factors := by
    funext u w
    exact setup_exact c w
  unfold lower
  rw [h]
  rfl

theorem lower_enc (c : Config p) :
    lower c .enc = (specification c).enc := by
  have h : execute c .enc = fun x => FinitePE.enc factors x.2.1 x.2.2 x.1 := by
    funext a w
    exact enc_exact c w a.1 a.2.1 a.2.2
  unfold lower
  rw [h]
  rfl

theorem lower_key (c : Config p) :
    lower c .keyGen = (specification c).keyGen := by
  have h : execute c .keyGen = fun a w =>
      if c.allow a.1.2 then selectKey c a.2 a.1.1 a.1.2 w else none := by
    funext a w
    exact key_exact c w a.1.1 a.2 a.1.2
  unfold lower
  rw [h]
  rfl

theorem lower_dec (c : Config p) :
    lower c .dec = (specification c).dec := by
  have h : execute c .dec = fun a _ => some (decrypt c.fit a.1.1 a.2 a.1.2.1 a.1.2.2) := by
    funext a w
    exact dec_exact c w a.1.1 a.2 a.1.2.1 a.1.2.2
  unfold lower
  rw [h]
  rfl

/-- The entire encoded core matches, including all input, coin and
output dimensions and behavior on invalid strings. -/
theorem machine_eq (c : Config p) : machine c = specification c := by
  unfold machine
  simp only [lower_setup, lower_key, lower_enc, lower_dec]

end
end AdvancedEncryption.ExpLUT.Practical.IR
