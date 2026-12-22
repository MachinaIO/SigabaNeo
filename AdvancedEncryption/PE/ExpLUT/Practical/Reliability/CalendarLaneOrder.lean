import PE.ExpLUT.Practical.Reliability.CalendarSkip
import PE.ExpLUT.Practical.Reliability.CalendarGPV

/-! A bijection from the calendar GPV event order to consecutive pairs of per-limb lane addresses. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Twin
open Compact GPV
set_option maxRecDepth 1900

abbrev Lane := Tower calendar × Fin calendar.n
abbrev Z := ℤ × ℤ
abbrev lanes := calendar.qPrimes.length*calendar.n

def rank : Lane ≃ Fin lanes := finProdFinEquiv
def order := List.ofFn rank.symm
def lo (i : Lane) : Event calendar := (i.1,i.2,⟨0,by decide⟩)
def hi (i : Lane) : Event calendar := (i.1,i.2,⟨1,by decide⟩)

theorem cover (i : Lane) : i ∈ order := by
  rw [order,List.mem_ofFn]
  exact ⟨rank i,rank.symm_apply_apply i⟩

theorem distinct : order.Nodup := List.nodup_ofFn.mpr rank.symm.injective

theorem unroll {α β : Type} {n : ℕ} (f : Fin (n*2) → α) (row : Fin n → β) (a b : β → α)
    (ha : ∀ (i : Fin n) (j : Fin (n*2)), j.val = i.val*2 → f j = a (row i))
    (hb : ∀ (i : Fin n) (j : Fin (n*2)), j.val = i.val*2+1 → f j = b (row i)) :
    List.ofFn f = (List.ofFn row).flatMap fun i => [a i,b i] := by
  rw [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn ?_)
  funext i
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact congrArg₂ List.cons (ha i _ rfl) (congrArg (fun y => [y]) (hb i _ rfl))

theorem index (i : Lane) : (rank i).val = i.1.val*32768+i.2.val := by
  change i.2.val+32768*i.1.val = _
  ring

theorem low_rank (i : Lane) : (Gadget.order calendar (lo i)).val = (rank i).val*2 := by
  rw [lo,gpv_order,index]
  rfl

theorem high_rank (i : Lane) : (Gadget.order calendar (hi i)).val = (rank i).val*2+1 := by
  rw [hi,gpv_order,index]

theorem schedule_pairs :
    schedule calendar = order.flatMap fun i => [lo i,hi i] := by
  rw [Gadget.schedule_eq,order]
  refine unroll (n := lanes) (Gadget.order calendar).symm rank.symm lo hi ?_ ?_
  · intro i j h
    apply (Gadget.order calendar).injective
    refine ((Gadget.order calendar).apply_symm_apply j).trans ?_
    apply Fin.ext
    rw [low_rank,Equiv.apply_symm_apply]
    exact h
  · intro i j h
    apply (Gadget.order calendar).injective
    refine ((Gadget.order calendar).apply_symm_apply j).trans ?_
    apply Fin.ext
    rw [high_rank,Equiv.apply_symm_apply]
    exact h

def base (j : ℕ) (i : Lane) := j+(rank i).val*768

def Aligned (j : ℕ) (xs : List Lane) (pos : ℕ) :=
  ∀ (k : ℕ) (i : Lane), xs[k]? = some i → pos+k*768 = base j i

theorem aligned (j : ℕ) : Aligned j order j := by
  intro k i h
  rw [order,List.getElem?_ofFn] at h
  split at h
  · cases h
    rw [base,Equiv.apply_symm_apply]
  · cases h

theorem Aligned.head {j x xs pos} (h : Aligned j (x::xs) pos) : pos = base j x := by
  simpa using h 0 x rfl

theorem Aligned.tail {j x xs pos} (h : Aligned j (x::xs) pos) :
    Aligned j xs (pos+384+384) := by
  intro k i hi
  have he := h (k+1) i hi
  omega

#print axioms schedule_pairs
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
