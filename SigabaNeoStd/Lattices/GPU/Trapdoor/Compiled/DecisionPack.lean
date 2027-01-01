import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Landing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-!
# Lane execution rules for the first decision
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : SymRegs}

/-- One ALU instruction whose operands are read from the symbolic registers. -/
theorem op {o : AluOp} {dst : Reg} {args : List (Src Reg)} {xs : List UInt64}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o dst args))
    (hs : sources ρ args = some xs) (ha : xs.length = o.arity)
    (hu : o.unspec (xs.map UInt64.toNat) = none)
    (v : UInt64) (he : o.apply (xs.map UInt64.toNat) = v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,v)::ρ) := by
  obtain ⟨vals,len⟩ := sources_ok h hw hs
  exact aluStep h hc hi (len.trans ha) _ vals hu v he

/-- A lane has reached `pc` without a store, holding the registers `ρ`. -/
def Reach (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (s : Thread) (pc : ℕ)
    (ρ : SymRegs) := ∃ z, Lane P t R M N s z blank ∧ Abs z pc ρ

theorem Reach.next {pc' : ℕ} (r : Reach P t R M N s pc ρ)
    (f : ∀ y, Abs y pc ρ → ∃ z, Lane P t R M N y z blank ∧ Abs z pc' σ) :
    Reach P t R M N s pc' σ := by
  obtain ⟨y,l,hy⟩ := r
  obtain ⟨z,k,hz⟩ := f y hy
  exact ⟨z,l.before k,hz⟩

theorem Reach.run {n : ℕ} (r : Reach P t R M N s pc ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (p : Pure C pc n ρ σ) : Reach P t R M N s (pc+n) σ :=
  r.next fun _ hy => p.run hc hw hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
