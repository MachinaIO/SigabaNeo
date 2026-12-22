import PE.ExpLUT.Practical.CircuitUniformHeadMotion
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

abbrev State (S : Type) := (S × Pos p) ⊕ (Option S × Pos p × Bool)
abbrev Rule (k : ℕ) (S : Type) :=
  S → Option Bool → (Fin k → Option Bool) → Action k Bool S

def beginTick (j : Pos p) (a : Action k Bool S) : Action k Bool (State p S) :=
  let u := first p j a.inputTape
  ⟨u.2.1,a.workTapes,a.output,some (.inr (a.state,u.1,u.2.2))⟩

def finishTick (s : Option S) (j : Pos p) (b : Bool) (x : Option Bool) :
    Action k Bool (State p S) :=
  let v := second p j b x
  ⟨v.2,fun _ => (none,0),none,s.map fun q => .inl (q,v.1)⟩

def transition (δ : Rule k S) : Rule k (State p S)
  | .inl (q,i), r, w => beginTick p i (δ q (peek p i r) w)
  | .inr (q,i,l), r, _ => finishTick p q i l r

def build (q : S) (δ : Rule k S) : MultiTapeTM k Bool (State p S) :=
  ofTr (.inl (q,1)) (transition p δ)

variable (tm : MultiTapeTM k Bool S)
noncomputable def install := build p tm.q₀ tm.tr

def project (c : Cfg k Bool S (p++x)) : Cfg k Bool (State p S) x :=
  ⟨c.state.map (fun q => .inl (q,view p c.inputPos)),physical p c.inputPos,
    c.workTapes,c.workTapePos,c.output⟩

theorem start : (install p tm).initCfg x = project p (tm.initCfg (p++x)) := by
  have a : view p (1 : Pos (p++x)) = 1 := by apply Fin.ext; rw [view_val]; simp
  have b : physical p (1 : Pos (p++x)) = 1 := by
    apply Fin.ext
    rw [physical_val]
    simp
  change Cfg.init (.inl (tm.q₀,1)) x = project p (Cfg.init tm.q₀ (p++x))
  simp [project,a,b]

theorem peek_project (c : Cfg k Bool S (p++x)) :
    peek p (view p c.inputPos) (project p c).inputSymbol = c.inputSymbol := by
  rw [read,read]
  exact peek_ok _ _

end Virtual
end ExpLUTSaved.Uniform
