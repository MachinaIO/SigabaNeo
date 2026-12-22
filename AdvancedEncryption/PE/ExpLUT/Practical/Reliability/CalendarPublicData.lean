import PE.ExpLUT.Practical.Reliability.CalendarPublicCheck

/-! Success of the finite Setup implies every eager uniform preflight succeeds. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Preflight
set_option maxRecDepth 2800

theorem public_of_setup {l : List Packet} (hs : (Load.setup l).isSome) : publicOK l := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp hs
  simp only [Load.setup,Load.setupFrom,bind,Option.bind_eq_some_iff] at h
  obtain ⟨T,_,L,_,A,hA,D,hD,Y,hY,H,hH,U,hU,C,hC,_⟩ := h
  have hh := Load.helper_count
  rw [public_iff]
  refine ⟨?_,?_,?_⟩
  · intro i
    have h₁ := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ hA 1) i
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h₁
    refine Option.isSome_iff_exists.mpr ⟨x,?_⟩
    rw [show 855+2*i.val = 265+2*(295+i.val) by omega]
    exact hx
  · apply cover
    · intro j
      exact Option.isSome_iff_exists.mpr ⟨_,GeneratedKey.gather_at _ hD j⟩
    · intro r j
      exact Option.isSome_iff_exists.mpr ⟨_,GeneratedKey.gather_at _ (GeneratedKey.gather_at _ hY r) j⟩
    · intro r j
      exact Option.isSome_iff_exists.mpr ⟨_,GeneratedKey.gather_at _ (GeneratedKey.gather_at _ hH r) j⟩
    · intro j
      have e := GeneratedKey.gather_at _ hU j
      rw [hh] at e
      exact Option.isSome_iff_exists.mpr ⟨_,e⟩
  · intro i
    have hi := i.isLt
    let r : Fin 2 := ⟨i.val/115200,by omega⟩
    let j : Fin (companions calendar) := ⟨i.val%115200,Nat.mod_lt _ (by decide)⟩
    have e := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ hC r) j
    have hb : r.val*companions calendar+j.val = i.val := by
      change i.val/115200*115200+i.val%115200 = _
      omega
    rw [hh,hb] at e
    exact Option.isSome_iff_exists.mpr ⟨_,e⟩

#print axioms public_of_setup
end Preflight

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
