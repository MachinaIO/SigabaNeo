import SigabaNeoStd.GPU.PTX.Block.Cuts
import SigabaNeoStd.GPU.PTX.Sym

/-! # Passing live registers between scalar paths and warp instructions -/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

def unpackRegs (rs : SymRegs) : Bindings := rs.map fun p => (p.1,p.2.toNat)

theorem unpackRegs_read (rs : SymRegs) (r : Reg) :
    readReg r (unpackRegs rs) = (look rs r).map UInt64.toNat := by
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,v⟩ := p
    by_cases h : r = i
    · subst r
      simp [unpackRegs,readReg,look]
    · have ne : Nat.beq i r = false := by
        change (i == r) = false
        exact beq_eq_false_iff_ne.mpr (Ne.symm h)
      simpa only [unpackRegs,List.map_cons,readReg,ite_eq_right h,look,ne,Bool.cond_false]
        using ih

theorem wire {s : Thread} {pc : ℕ} {rs : SymRegs} :
    Live s (point pc (unpackRegs rs)) ↔ Abs s pc rs := by
  constructor
  · intro h
    refine ⟨h.safe,h.pc,fun r v eq => h.reg _ _ ?_⟩
    change readReg r (unpackRegs rs) = _
    rw [unpackRegs_read,eq]
    rfl
  · intro h
    refine ⟨h.2.1,h.1,?_⟩
    intro r n eq
    change readReg r (unpackRegs rs) = _ at eq
    rw [unpackRegs_read] at eq
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact h.2.2 r v hv

end PtxSym.Block.Scalar
