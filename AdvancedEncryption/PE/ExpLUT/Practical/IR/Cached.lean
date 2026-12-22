import PE.ExpLUT.Practical.IR.RowTable

/-! Key creation and decryption interpreters parameterized by the same immutable public cache. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Backend
open ExpLUTIR.Micro

variable (h : Eval.Two p) (K : PK p) (F : FinitePE.BP p)

def freeze := Eval.compile h K F

theorem freeze_eq : (freeze h K F).1 = evalPublic K F :=
  (Eval.reuse h K F (fun _ => 0)).2.1

theorem consume_eq (C : CT p) : Eval.use h K C F (freeze h K F).2 =
    (evaluate K C F).2 := (Eval.reuse h K F (fun _ => C)).2.2 0

/-- Specialization of the canonical KeyGen graph. The public cache
depends only on public data. The trap-dependent preparation is private. -/
def privateOps (c : Config p) (w : List Bool) (T : Trap p) (b : Mat p) :
    Interpreter (concrete p)
  | .evalPK,_ => some b
  | .samplePre,x => Sampler.shared c w T x
  | o,x => interpret c w o x

def issue (c : Config p) (w : List Bool) (T : Trap p) (b : Mat p) :=
  call (s:=.keyGen) (privateOps c w T b) (program .keyGen) ((K,T),F)

theorem issue_eq (c : Config p) (w : List Bool) (T : Trap p) :
    issue K F c w T (freeze h K F).1 = execute c .keyGen ((K,T),F) w := by
  rw [freeze_eq]
  change ((if c.allow T then some () else none).bind fun _ =>
    (banks p c.sampling w).1.bind fun v =>
      (Sampler.shared c w T (residuals K T (evalPublic K F) v)).bind
        (fun a => (checkedKey v a).bind some)) = _
  simp only [Sampler.one_preparation]
  rfl

/-- Dec only retains the public cache. It cannot request fresh
columns or inspect the preparation handle. -/
def readOps (c : Config p) (b : Mat p × Eval.Log F) : Interpreter (concrete p)
  | .evalPK,_ => some b.1
  | .evalCT,x => some (Eval.use h K x.2.1 F b.2)
  | .extendCT,x => some (expanded x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .inner,x => some (innerProduct x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .decode,y => some (roundBit c.fit y)
  | _,_ => none

def openCipher (c : Config p) (k : Key p) (C : CT p) (b : Mat p × Eval.Log F) :=
  call (s:=.dec) (readOps h K F c b) (program .dec) ((K,k,C),F)

theorem open_eq (c : Config p) (k : Key p) (C : CT p) (w : List Bool) :
    openCipher h K F c k C (freeze h K F) = execute c .dec ((K,k,C),F) w := by
  change some (roundBit c.fit (innerProduct K C k (expanded K C (freeze h K F).1
      (Eval.use h K C F (freeze h K F).2)))) = _
  rw [freeze_eq,consume_eq]
  rfl

theorem cached (c : Config p) (w : List Bool) (T : Trap p) :
    let b := freeze h K F
    issue K F c w T b.1 = (if c.allow T then selectKey c F K T w else none) ∧
    ∀ k C, openCipher h K F c k C b = some (decrypt c.fit K F k C) := by
  refine ⟨(issue_eq h K F c w T).trans (key_exact c w K F T),fun k C => ?_⟩
  exact (open_eq h K F c k C []).trans (dec_exact c [] K F k C)
end Backend

end
end AdvancedEncryption.ExpLUT.Practical.IR
