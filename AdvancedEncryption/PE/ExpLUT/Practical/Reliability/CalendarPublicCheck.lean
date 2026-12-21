import PE.ExpLUT.Practical.Reliability.CalendarPreflight

/-! All three public preflight ranges including the companion tail and rank-major helper interleave. -/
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

def publicOK (l : List Packet) : Prop :=
  uniform l (anchors+2*295*narrowWords) 295 (calendar.qPrimes ++ calendar.pPrimes) ∧
  uniform l message ((compact-message)/narrowWords) calendar.qPrimes ∧
  uniform l compact (2*blocks) (calendar.qPrimes ++ calendar.pPrimes)

theorem public_iff (l : List Packet) :
    publicOK l ↔
    (∀ i : Fin 295, (Load.publicWide l (855+2*i.val)).isSome) ∧
    (∀ i : Fin 5642, (Load.publicNarrow l (1445+i.val)).isSome) ∧
    (∀ i : Fin 230400, (Load.publicWide l (7087+2*i.val)).isSome) := by
  have hn : calendar.qPrimes.length*32768*128 = narrowWords := rfl
  have hw : (calendar.qPrimes ++ calendar.pPrimes).length*32768*128 = 2*narrowWords := rfl
  rw [publicOK,uniform_iff _ _ _ calendar.Q,uniform_iff _ _ _ calendar.q,
    uniform_iff _ _ _ calendar.Q,hn,hw]
  have ha : anchors+2*295*narrowWords = left+855*narrowWords := rfl
  have hm : message = left+1445*narrowWords := rfl
  have hc : compact = left+7087*narrowWords := rfl
  rw [show (compact-message)/narrowWords = 5642 by rfl,show 2*blocks = 230400 by rfl,ha,hm,hc]
  have h₁ (a b : ℕ) : left+a*narrowWords+b*(2*narrowWords) =
      left+(a+2*b)*narrowWords := by ring
  have h₂ (a b : ℕ) : left+a*narrowWords+b*narrowWords =
      left+(a+b)*narrowWords := by ring
  simp only [h₁,h₂,Load.publicNarrow,Load.publicWide]

/-- Invert the two-row, rank-major interleave used by the helper
preflight. The logical list of 2,700 helpers is row-major. -/
theorem helper (k : ℕ) (hk : k < 5400) :
    ∃ (r : Fin 2) (j : Fin (helpers calendar)),
      (j.val/60*2+r.val)*60+j.val%60 = k := by
  refine ⟨⟨k/60%2,by omega⟩,⟨k/120*60+k%60,by rw [Load.helper_count];omega⟩,?_⟩
  dsimp only
  omega

theorem cover (f : ℕ → Option (R calendar))
    (hD : ∀ j : Fin 2, (f (1445+j.val)).isSome)
    (hI : ∀ (r : Fin 2) (j : Fin (m calendar)), (f (1445+2+r.val*60+j.val)).isSome)
    (hH : ∀ (r : Fin 2) (j : Fin (helpers calendar)),
      (f (1567+((j.val/60)*2+r.val)*60+j.val%60)).isSome)
    (hU : ∀ j : Fin 120, (f (6967+j.val)).isSome) (i : Fin 5642) :
    (f (1445+i.val)).isSome := by
  have hi := i.isLt
  by_cases hd : i.val < 2
  · exact hD ⟨_,hd⟩
  by_cases h₁ : i.val < 122
  · have e := hI ⟨(i.val-2)/60,by omega⟩ ⟨(i.val-2)%60,Nat.mod_lt _ (by decide)⟩
    dsimp only at e
    rw [show 1445+2+(i.val-2)/60*60+(i.val-2)%60 = 1445+i.val by omega] at e
    exact e
  by_cases h₂ : i.val < 5522
  · obtain ⟨r,j,h⟩ := helper (i.val-122) (by omega)
    have e := hH r j
    rw [Nat.add_assoc,h,show 1567+(i.val-122) = 1445+i.val by omega] at e
    exact e
  have e := hU ⟨i.val-5522,by omega⟩
  dsimp only at e
  rw [show 6967+(i.val-5522) = 1445+i.val by omega] at e
  exact e

#print axioms public_iff
#print axioms cover
end Preflight

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
