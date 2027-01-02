import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partial

/-! # Per-lane register values preserved across a shuffle tree -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

abbrev Saved := List (Reg × (ℕ → UInt64))

def list (ρ : Saved) (i : ℕ) : SymRegs := ρ.map fun p => (p.1,p.2 i)

def bank (ρ : Saved) (w : Fin 8) : Bank :=
  ρ.map fun p => (p.1,fun k => (p.2 (threadId w k)).toNat)

def liveAt (a : Stage) (v : ℤ) (ρ : Saved) (i : ℕ) : SymRegs :=
  (a.low,u (lo v)) :: match a.high with
    | some d => (d,u (hi v)) :: list ρ i
    | none => list ρ i

theorem fits {a : Stage} (ha : a.saved = []) (ρ : Saved) (w : Fin 8) (x : ℕ → ℤ) (k : Fin 32) :
    Fits (a.input x (bank ρ w)) k := by
  have h₀ : lower x k < 2^64 := by unfold lower lo; omega
  have h₁ : upper x k < 2^64 := by unfold upper hi; omega
  have keep : Fits (bank ρ w) k := by
    intro _ h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact UInt64.toNat_lt _
  intro v h
  cases hh : a.high <;> simp only [Stage.input,Stage.pack,hh,ha,List.nil_append,List.mem_cons] at h
  · rcases h with rfl|h
    · exact h₀
    · exact keep _ h
  · rcases h with rfl|rfl|h
    · exact h₀
    · exact h₁
    · exact keep _ h

theorem reg_words {a : Stage} (ha : a.saved = []) (ρ : Saved) (w : Fin 8)
    (x : ℕ → ℤ) (k : Fin 32) :
    Warp.words (a.input x (bank ρ w)) k = liveAt a (x k) ρ (threadId w k) := by
  cases hh : a.high <;>
    simp [Stage.input,Stage.pack,Warp.words,bank,hh,ha,liveAt,list,lower,upper,Function.comp_def]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
