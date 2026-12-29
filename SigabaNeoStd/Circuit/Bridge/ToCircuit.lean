import SigabaNeoStd.Circuit.Bridge.Run
import SigabaNeoStd.Circuit.Bridge.Wrap

/-! A clocked multi-tape machine as a NAND circuit at its declared interface.
Only the finite control and window are used to construct the transition logic. -/
namespace SigabaNeo.Fixed.Machine
open Simulation SigabaNeo.Circuit.Direct
noncomputable section
set_option autoImplicit false

variable {Γ Δ : List Ty} (m : Machine Γ Δ)

def block : Block :=
  letI := m.finite
  letI := Fintype.ofFinite m.State
  letI := Classical.typeDecidableEq m.State
  simulate m.tm (total Γ+m.coins) m.time (total Δ)

def compiled : Circuit Γ Δ := wrap Γ Δ m.coins m.block

def stepWork : Nat :=
  letI := m.finite
  letI := Fintype.ofFinite m.State
  letI := Classical.typeDecidableEq m.State
  (Simulation.cycle m.tm (total Γ+m.coins) m.time (total Δ)).work

theorem compiled_work : m.compiled.work = m.time * m.stepWork := by
  let _ := m.finite
  let _ := Fintype.ofFinite m.State
  let _ := Classical.typeDecidableEq m.State
  rw [compiled,wrap_work]
  exact simulate_work _ _ _ _

theorem compiled_coins : m.compiled.coins = m.coins := wrap_coins _ _ _ _

theorem compiled_run (ρ : Env Γ) (r : BitVec m.compiled.coins) :
    m.compiled.run ρ r = m.output ρ (r.cast m.compiled_coins).toFin := by
  let _ := m.finite
  let _ := Fintype.ofFinite m.State
  let _ := Classical.typeDecidableEq m.State
  apply wrap_correct ρ _ m.coins m.block
  intro x hx
  let c := (r.cast m.compiled_coins).toFin
  have hi : (inputCode Γ m.coins (ρ,c)).length = total Γ+m.coins := by
    simp [inputCode,encode_size,word,total]
  have ho : (outputCode Δ (m.output ρ c)).length = total Δ := encode_size _
  exact simulate_correct m.tm (m.correct (ρ,c)) hi ho hx

theorem compiled_law : m.compiled.law = m.law := by
  suffices ∀ (n k : Nat) (eq : n = k) (f : BitVec n → Env Δ) (v : Tape k → Env Δ),
      (∀ r, f r = v (r.cast eq).toFin) →
      Fixed.law n (fun i => f (BitVec.ofFin i)) = Fixed.law k v from
    funext fun x => this _ _ m.compiled_coins (m.compiled.run x) (m.output x) (m.compiled_run x)
  rintro n _ rfl f v hv
  simp only [hv,BitVec.cast_eq,BitVec.toFin_ofFin]

theorem toCircuit :
    ∃ g : Circuit Γ Δ, g.law = m.law ∧
      ∃ h : g.coins = m.coins, ∀ x r, g.run x r = m.output x (r.cast h).toFin :=
  ⟨m.compiled,m.compiled_law,m.compiled_coins,m.compiled_run⟩

end
end SigabaNeo.Fixed.Machine
