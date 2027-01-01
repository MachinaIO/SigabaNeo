import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBlocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceSites

/-!
# Passing 64-bit registers into and out of widened arithmetic blocks

Only the boundary registers must fit 64 bits. Each block preserves the
part of the caller's register list outside its write set.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance.Trace
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (word Holds Covers)
open Sum.DecisionFirst.FP (look_mem)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : LiftFix.Words}
variable {W : ℕ → Bool} {γ : SymRegs}

/-- Values at an interface with the symbolic 64-bit registers. -/
def fits : LiftFix.Words → Prop
  | [] => True
  | (_,v)::rest => v < 2^64 ∧ fits rest

def reads (γ : SymRegs) : LiftFix.Words → Prop
  | [] => True
  | (r,v)::rest => look γ r = some (u v) ∧ reads γ rest

def push : LiftFix.Words → SymRegs → SymRegs
  | [], γ => γ
  | (r,v)::rest, γ => (r,u v)::push rest γ

private theorem fetch (a : Abs s pc γ) (b : fits ρ) (c : reads γ ρ) :
    ∀ e ∈ ρ, s.regs e.1 = some e.2 := by
  induction ρ with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨i,v⟩
    rw [fits] at b
    rw [reads] at c
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact (a.2.2 i _ c.1).trans (congrArg some (toNat_ofNat_lt b.1))
    exact ih b.2 c.2 e h

theorem enter (W : ℕ → Bool) (a : Abs s pc γ) (b : fits ρ) (c : reads γ ρ) :
    Trace P t R M N W s pc ρ :=
  start W (holds a.1 a.2.1 (fetch a b c))

private theorem readBack {z : Thread} (a : Holds z pc ρ) (b : fits ρ)
    (frame : ∀ r v, look γ r = some v → z.regs r = some v.toNat) :
    ∀ r v, look (push ρ γ) r = some v → z.regs r = some v.toNat := by
  intro r v e
  suffices (∃ w, word ρ r = some w ∧ w = v.toNat) ∨ look γ r = some v from by
    rcases this with ⟨w,h,eq⟩|h
    · rw [← eq]
      exact a.regs _ _ h
    exact frame _ _ h
  clear a frame
  induction ρ with
  | nil => exact .inr e
  | cons p ps ih =>
    rcases p with ⟨i,x⟩
    rw [fits] at b
    rw [push,look] at e
    rw [word]
    cases eq : Nat.beq i r <;> rw [eq] at e
    · exact ih b.2 e
    cases e
    exact .inl ⟨x,rfl,(toNat_ofNat_lt b.1).symm⟩

theorem leave {pc' : ℕ} (r : Trace P t R M N W s pc' ρ)
    (b : fits ρ) (hs : Abs s pc γ) (outside : ∀ e ∈ γ, W e.1 = false) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z pc' (push ρ γ) := by
  obtain ⟨z,l,h,f⟩ := r
  refine ⟨z,l,h.fault,h.pc,readBack h b (fun i v e => ?_)⟩
  obtain ⟨a,ha,rfl⟩ := look_mem e
  rw [f _ (outside a ha)]
  exact hs.2.2 _ _ e

/-- A prefix does not change a register it does not list. -/
theorem look_past : ∀ {σ : LiftFix.Words} {r : ℕ}, word σ r = none →
    look (push σ γ) r = look γ r
  | [], _, _ => rfl
  | (a,x)::σ, r, k => by
    change (bif Nat.beq a r then some (UInt64.ofNat x) else look (push σ γ) r) = _
    unfold word at k
    cases e : Nat.beq a r <;> rw [e] at k
    · exact look_past k
    · cases k

/-- Return only the output registers and the caller's unshadowed frame. -/
theorem replace {pc' : ℕ} (r : Trace P t R M N W s pc' ρ) (b : fits ρ)
    (hγ : ∀ e ∈ γ, W e.1 = false ∧ word σ e.1 = none) (hs : Abs s pc (push σ γ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z pc' (push ρ γ) := by
  refine r.leave b (pc := pc) ⟨hs.1,hs.2.1,?_⟩ (fun e he => (hγ e he).1)
  intro i v k
  obtain ⟨c,hc,rfl⟩ := look_mem k
  exact hs.2.2 _ _ ((look_past (hγ c hc).2).trans k)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance.Trace
