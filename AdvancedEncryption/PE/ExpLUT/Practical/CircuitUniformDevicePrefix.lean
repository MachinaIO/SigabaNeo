import PE.ExpLUT.Practical.CircuitUniformExplicit

/-! Executable specialization of an arbitrary controller. The packed
successor encodes the finite prefix index and the correction phase.
The number of work tapes does not change. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Virtual (Rule)
variable {k n m r : ℕ} {S : Type}

namespace Device
open Virtual (State)
variable (d : Device) (p : List Bool)

def index (n : ℕ) (p : List Bool) :
    State p (Fin n) ≃ Fin (Virtual.states n p.length) :=
  let i : Virtual.Pos p ≃ Fin (p.length+2) := Equiv.refl _
  let run := (Equiv.prodCongr (Equiv.refl (Fin n)) i).trans finProdFinEquiv
  let z := (Equiv.prodCongr i finTwoEquiv.symm).trans finProdFinEquiv
  let fix := (Equiv.prodCongr (finSuccEquiv n).symm z).trans finProdFinEquiv
  (Equiv.sumCongr run fix).trans finSumFinEquiv

def specialize : Device :=
  pack (index d.states p) (.inl (d.initial,1)) (Virtual.transition p d.action)

def staged (c e n : ℕ) := (d.specialize p).machine (2*Virtual.clock c e p.length n)

theorem install_eq :
    Virtual.install p d.model = Virtual.build p d.initial d.action := by
  have t : d.model.tr = d.action := by funext s i w; exact tr_ofTr _ _ _ _ _
  rw [Virtual.install,t]
  rfl

theorem specialize_run (r : ℕ) (x : List Bool) :
    ((d.specialize p).machine (2*r)).run x = (d.machine r).run (p++x) := by
  rw [d.ofTM,←Virtual.law]
  unfold Virtual.machine
  rw [install_eq]
  exact pack_run (index d.states p) _ _ _ _

theorem exact (c e n : ℕ) (x : List Bool) :
    (d.staged p c e n).run x = (Virtual.staged d.model c e p n).run x := by
  rw [staged,specialize_run,d.ofTM,Virtual.staged,Virtual.law]

theorem states_eq (c e n : ℕ) :
    (d.staged p c e n).states = (Virtual.staged d.model c e p n).states := by
  rw [Virtual.staged,Virtual.states_eq,Nat.card_fin]
  rfl

theorem desc_eq (c e n : ℕ) :
    (d.staged p c e n).descLen = (Virtual.staged d.model c e p n).descLen := by
  rw [Machine.descLen,states_eq,Machine.descLen]
  rfl

theorem cost_eq (c e n : ℕ) :
    (d.staged p c e n).cost = (Virtual.staged d.model c e p n).cost := by
  rw [Machine.cost,desc_eq,Machine.cost]
  rfl

theorem charges {P : ℕ → List Bool} {N : ℕ → ℕ} {c e g : ℕ}
    (a : Virtual.Charges (fun i => Virtual.staged d.model c e (P i) (N i)) g e) :
    Virtual.Charges (fun i => d.staged (P i) c e (N i)) g e :=
  ⟨fun _ => deterministic _ _,a.states.mono fun _ => (d.states_eq _ _ _ _).le,
    a.description.mono fun _ => (d.desc_eq _ _ _ _).le,a.time,
    a.cost.mono fun _ => (d.cost_eq _ _ _ _).le⟩

end Device
end ExpLUTSaved.Uniform
