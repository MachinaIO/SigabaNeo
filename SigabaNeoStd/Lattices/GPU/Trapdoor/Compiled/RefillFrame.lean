import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionKernel

/-!
# The persistent registers across the two warp trees of both decision kernels
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

/-- A lane index selects the value of each register in the frame. Only
thread zero reloads and updates the 352-bit sum. -/
abbrev Saved := List (Reg × (ℕ → UInt64))

def accumulator (x : ℕ) : Saved :=
  (List.range 11).map fun k => (22-k,fun i => if i = 0 then u (Fixed.word x k) else 0)

def frame (a : UInt64) (j x : ℕ) : Saved :=
  [(9,u),(10,fun i => if i = 0 then 0 else 1),(11,fun _ => u j),
   (3,fun _ => a),(4,fun _ => 1572864),(5,fun _ => 1572896),
   (6,fun _ => 1572928),(7,fun _ => 1572952),(8,fun _ => 1572976),
   (24,fun i => low32 (u i &&& 31)),
   (28,fun i => low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632))),
   (30,fun i => low32 (1024 + shl32 (u i) 4)),
   (31,fun i => shl64 (u i) 4)] ++ accumulator x

/-- The two reductions only differ in the registers kept live across the trees.
The initial pass carries the address of the high word of the current plane. -/
inductive Pass where
  | refill (shape : Shape)
  | initial (count : ℕ)

def Pass.pc : Pass → ℕ → ℕ
  | .refill σ => σ.pc
  | .initial _ => fun n => n+1

def Pass.reg : Pass → ℕ → ℕ
  | .refill σ => σ.reg
  | .initial _ => fun r => if r = 33 ∨ r = 34 then r+10 else r+7

def Pass.kernel : Pass → ℕ → ℕ → KDecoded
  | .refill σ => σ.kernel
  | .initial _ => DecisionFirst.kernel

def sumReg (k : ℕ) := if k = 10 then 17 else 28-k

def initialFrame (n : ℕ) (a : UInt64) (j x : ℕ) : Saved :=
  [(18,u),(15,fun _ => u n),(40,fun _ => u j),(6,fun _ => 1572864),(7,fun _ => 1572896),
   (29,fun i => low32 (u i &&& 31)),
   (33,fun i => low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632))),
   (35,fun i => low32 (1024 + shl32 (u i) 4)),
   (39,fun i => a + u (16*i))] ++
   (List.range 11).map fun k => (sumReg k,fun i => if i = 0 then u (Fixed.word x k) else 0)

def Pass.frame : Pass → UInt64 → ℕ → ℕ → Saved
  | .refill _ => Refill.frame
  | .initial n => initialFrame n

macro "passes " s:ident : tactic =>
  `(tactic| (
    rcases $s:ident with (_ | _) | n
    on_goal 1 => (let $s : Pass := .refill .binary)
    on_goal 2 => (let $s : Pass := .refill .split)
    on_goal 3 => (let $s : Pass := .initial n)))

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

/-- The input and output stages of the 32-lane and eight-lane reductions. -/
def partials (σ : Pass) := pair (σ.pc 52) (σ.reg 33) (σ.reg 34)
def subtotal (σ : Pass) := pair (σ.pc 154) (σ.reg 148) (σ.reg 152)
def totals (σ : Pass) := pair (σ.pc 170) (σ.reg 162) (σ.reg 163)
def result (σ : Pass) := pair (σ.pc 232) (σ.reg 159) (σ.reg 160)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
