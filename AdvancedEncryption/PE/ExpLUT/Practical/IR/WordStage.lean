import PE.ExpLUT.Practical.IR.WordReuse

/-! Replace the private sampling node by the physical word interpreter and specialize encoded stages. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open ExpLUTIR.Micro SpectralSampler
variable {P : Profile p} {I : Input p} {d : ℕ} {u : Output}


variable (h : Eval.Two p) (c : Config p) (q : Settings c.profile) (init : ℕ → Buffer)

/-- Specialize the typed interpreter on the same PEIR key graph as
the branch backend. The two caches have different lifetimes. -/
def privateOps (t : List Bool) (f : (Fin p.W → Input p) → Option (Fin p.W → Column p)) (b : Mat p) :
    Interpreter (concrete p)
  | .evalPK,_ => some b
  | .samplePre,x => f x
  | o,x => interpret c t o x

def issue (K : PK p) (F : FinitePE.BP p) (T : Trap p) (t : List Bool) :=
  call (s:=.keyGen) (privateOps c t (columns c q init t T) (Backend.freeze h K F).1)
    (program .keyGen) ((K,T),F)

theorem expand (K : PK p) (F : FinitePE.BP p) (T : Trap p) (t : List Bool)
    (f : (Fin p.W → Input p) → Option (Fin p.W → Column p)) :
    call (s:=.keyGen) (privateOps c t f (evalPublic K F)) (program .keyGen) ((K,T),F) =
      ((if c.allow T then some () else none).bind fun _ =>
        (banks p c.sampling t).1.bind fun v =>
          (f (residuals K T (evalPublic K F) v)).bind
            (fun a => (checkedKey v a).bind some)) := rfl

theorem issue_eq (b : Certified q) (mode : direct c.sampling)
    (K : PK p) (F : FinitePE.BP p) (T : Trap p) (t : List Bool)
    (admitTrap : c.allow T = true → q.accepts T = true) :
    issue h c q init K F T t = IR.execute c .keyGen ((K,T),F) t := by
  rw [issue,Backend.freeze_eq,key_exact,expand]
  split
  next ok =>
    have e (v) := columns_eq c b mode init t (residuals K T (evalPublic K F) v)
      (fun _ => rfl) (admitTrap ok)
    have ret (a : Option (Key p)) : a.bind some = a := by cases a <;> rfl
    simp only [e]
    simp only [targets_exact,ret,present]
    exact banks_exact c t F K T
  rfl

def run : (s : ExpLUTIR.Stage) → Value p s.input → List Bool → Option (Value p s.output)
  | .keyGen,((K,T),F),w => issue h c q init K F T w
  | s,x,w => Backend.run h c s x w

def stage (s : ExpLUTIR.Stage) :=
  FinitePE.stage (inCodec c.fit s) (outCodec c.fit s) (c.bits s) (run h c q init s)

def core : Core p where
  setup := stage h c q init .setup
  keyGen := stage h c q init .keyGen
  enc := stage h c q init .enc
  dec := stage h c q init .dec
  deterministic := rfl

theorem core_eq (b : Certified q) (mode : direct c.sampling)
    (hgate : ∀ T, c.allow T = true → q.accepts T = true) :
    core h c q init = machine c := by
  have e : run h c q init = IR.execute c := by
    rw [← Backend.run_eq h c]
    funext s x t
    cases s with
    | setup | enc | dec => rfl
    | keyGen =>
      rw [Backend.run_eq]
      exact issue_eq h c q init b mode _ _ _ _ (hgate _)
  unfold core stage
  rw [e]
  rfl

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
