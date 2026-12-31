import SigabaNeoStd.GPU.PTX.Block.Exchange
import SigabaNeoStd.GPU.PTX.Block.Symbolic

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A warp register maps the physical lane to a bit pattern. The raw
intermediate registers can be wider than the source PTX registers, for
example when the decoder expands add.cc with a 128-bit temporary. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev Value := Fin 32 → ℕ
abbrev Bank := List (Reg × Value)

def find : Bank → Reg → Option Value
  | [], _ => none
  | (r,x)::ρ, d => cond (Nat.beq r d) (some x) (find ρ d)

def src (ρ : Bank) : Src Reg → Option Value
  | .reg r => find ρ r
  | .imm n => some (fun _ => n)
  | _ => none

def args (ρ : Bank) : List (Src Reg) → Option (List Value)
  | [] => some []
  | a::as => (src ρ a).bind fun v => (args ρ as).map (v :: ·)

structure Holds (e : Env Reg Loc) (s : Thread) (pc : ℕ) (ρ : Bank) : Prop where
  safe : s.fault = false
  line : s.pc = pc
  get : ∀ d v, find ρ d = some v → s.regs d = some (v e.lane)

variable {e : Env Reg Loc} {s : Thread} {pc : ℕ} {ρ σ : Bank} {d : Reg} {x : Value}

theorem Holds.set (h : Holds e s pc ρ) (d : Reg) (v : Value) :
    Holds e (s.set d (v e.lane)) pc ((d,v)::ρ) := by
  refine ⟨h.safe,h.line,?_⟩
  intro r y hy
  rw [TState.set]
  by_cases hr : d = r
  · subst d
    rw [find,Nat.beq_refl,Bool.cond_true] at hy
    rw [← Option.some.inj hy]
    simp
  · have he : Nat.beq d r = false := by
      cases h : Nat.beq d r
      · rfl
      · exact (hr (Nat.eq_of_beq_eq_true h)).elim
    rw [find,he,Bool.cond_false] at hy
    simp [Ne.symm hr,h.get r y hy]

theorem Holds.adv (h : Holds e s pc ρ) : Holds e s.adv (pc+1) ρ :=
  ⟨h.safe,congrArg (·+1) h.line,h.get⟩

theorem Holds.resume (h : Holds e s pc ρ) : Holds e (Block.resume s) (pc+1) ρ :=
  ⟨h.safe,congrArg (·+1) h.line,h.get⟩

theorem Holds.val (h : Holds e s pc ρ) {a : Src Reg} (ha : src ρ a = some x) :
    s.val e a = some (x e.lane) := by
  cases a with
  | reg r => exact h.get r x ha
  | imm n => cases ha; rfl
  | _ => cases ha

theorem Holds.args (h : Holds e s pc ρ) {as : List (Src Reg)} {vs : List Value}
    (ha : args ρ as = some vs) : as.mapM (s.val e) = some (vs.map (· e.lane)) := by
  induction as generalizing vs with
  | nil => cases ha;rfl
  | cons a as ih =>
    rw [Warp.args] at ha
    cases hx : src ρ a <;> rw [hx] at ha
    · cases ha
    cases hy : Warp.args ρ as <;> rw [hy] at ha
    · cases ha
    cases ha
    rw [List.mapM_cons,h.val hx,ih hy]
    rfl

def live (ρ : Bank) : Bank → Prop
  | [] => True
  | (r,x)::σ => find ρ r = some x ∧ live ρ σ

theorem Holds.sub (h : Holds e s pc ρ) (l : live ρ σ) : Holds e s pc σ := by
  refine ⟨h.safe,h.line,?_⟩
  intro r v
  induction σ with
  | nil => intro x;cases x
  | cons a σ ih =>
    rcases a with ⟨d,x⟩
    intro hv
    rw [find] at hv
    cases he : Nat.beq d r <;> rw [he] at hv
    · exact ih l.2 hv
    · obtain rfl := Nat.eq_of_beq_eq_true he
      cases hv
      exact h.get _ _ l.1

end PtxSym.Block.Warp
