import SigabaNeoStd.Circuit.Bridge.Clock

/-! A typed circuit as a concrete one-work-tape machine. The clock and size
bounds are computed from public wiring and apply to every input and coin tape. -/
namespace SigabaNeo.Fixed.Circuit
open Compilation Simulation Turing
set_option autoImplicit false

variable {Γ Δ : List Ty} (g : Circuit Γ Δ)

def program : Compilation.Program := compile g

theorem program_gates : g.program.gates.length = g.work :=
  (compile_valid g).gates

theorem program_correct (ρ : Env Γ) (r : BitVec g.coins) :
    g.program.eval (encode ρ ++ word r) = encode (g.run ρ r) :=
  (compile_correct g ρ r).2

def compiled : Machine Γ Δ where
  coins := g.coins
  output := g.output
  tapes := 1
  State := Control g.program.script
  finite := inferInstance
  tm := machine g.program.script
  time := g.program.time
  space := g.program.time+1
  correct := by
    rintro ⟨ρ,r⟩
    let bs := encode ρ ++ word (BitVec.ofFin r)
    have hi : g.program.input = bs.length := by
      simp only [bs,program,(compile_valid g).inputs,List.length_append,encode_size,word,
        List.length_ofFn,total]
    have h := machine_correct g.program.script bs
    rw [g.program.script_correct bs hi,← g.program.time_eq,show g.program.script.length+2 =
        g.program.time+1 by rw [g.program.time_eq]] at h
    rw [show g.program.eval bs = encode (g.run ρ (BitVec.ofFin r)) from g.program_correct _ _] at h
    exact h

theorem compiled_law : g.compiled.law = g.law := rfl

theorem compiled_time : g.compiled.time = g.program.time := rfl

theorem compiled_time_le :
    g.compiled.time ≤ bound (total Γ+g.coins) g.work (total Δ) :=
  (compile_valid g).time_le

theorem compiled_halts_iff (bs : List Bool) (t : Nat) :
    (g.compiled.tm.runFrom (g.compiled.tm.initCfg bs) t).Halted ↔ g.compiled.time ≤ t :=
  g.program.halts_iff bs t

theorem compiled_states : Nat.card g.compiled.State = 4 * g.compiled.time := by
  change Nat.card (Control g.program.script) = 4 * g.program.time
  rw [g.program.time_eq]
  simp only [Control,Latches,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  exact Nat.mul_comm _ _

theorem compiled_cost :
    let t := g.program.time
    g.compiled.cost = 1+t+g.coins+(4*t)*9*(8+Nat.size (4*t)) := by
  unfold Machine.cost
  rw [g.compiled_states]
  rfl

theorem toMachine :
    ∃ m : Machine Γ Δ, m.law = g.law ∧
      ∃ h : m.coins = g.coins, ∀ x r, m.output x r = g.run x ((BitVec.ofFin r).cast h) :=
  ⟨g.compiled,rfl,rfl,fun _ _ => rfl⟩

end SigabaNeo.Fixed.Circuit
