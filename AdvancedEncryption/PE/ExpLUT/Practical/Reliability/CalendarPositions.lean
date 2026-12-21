import PE.ExpLUT.Practical.Reliability.CalendarPackedSetup

/-! Exact polynomial addresses and coverage of the five disjoint key regions. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
set_option maxRecDepth 3300
abbrev Wave := Fin 256
abbrev Rank := Fin 45
abbrev Half := Fin 30
abbrev Lane := Fin 60
abbrev Col := Fin calendar.keyLength

theorem key_size : calendar.keyLength = 774716 := by
  rw [Params.keyLength,count];rfl

def posA (i : Wave) (j : Fin 295) : Col :=
  ⟨i.val*295+j.val,by rw [key_size];omega⟩
def posH (i : Wave) (r : Rank) (j : Lane) : Col :=
  ⟨75520+i.val*2700+r.val*60+j.val,by rw [key_size];omega⟩
def posD (i : Wave) (j : Half) : Col :=
  ⟨766720+i.val*30+j.val,by rw [key_size];omega⟩
def posI (i : Wave) : Col := ⟨774400+i.val,by rw [key_size];omega⟩
def posO (j : Lane) : Col := ⟨774656+j.val,by rw [key_size];omega⟩

section
variable {α : Type} [AddCommMonoid α]

def spanSum (f : ℕ → α) (s n : ℕ) := ∑ j : Fin n, f (s+j.val)

theorem split_run (f : ℕ → α) (s n k : ℕ) :
    spanSum f s (n+k) = spanSum f s n + spanSum f (s+n) k := by
  simp only [spanSum,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,add_assoc]

theorem batch_run (f : ℕ → α) (s n k : ℕ) :
    spanSum f s (n*k) = ∑ i : Fin n, spanSum f (s+i.val*k) k := by
  unfold spanSum
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg f ?_
  rw [finProdFinEquiv_apply_val]
  ring

theorem total_run {n k : ℕ} (f : Fin n → α) (h : n = k) :
    (∑ j, f j) = spanSum (atD f) 0 k := by
  subst k
  simp only [spanSum,zero_add,atD,dite_eq_left (Fin.isLt _),Fin.eta]

/-- Five contiguous regions, with the helper loop transposed to
stream one public helper at a time. -/
theorem parts (f : Col → α) :
    (∑ j, f j) =
      (∑ i, ∑ j, f (posA i j)) +
      (∑ r, ∑ i, ∑ j, f (posH i r j)) +
      (∑ i, ∑ j, f (posD i j)) +
      (∑ i, f (posI i)) +
      ∑ j, f (posO j) := by
  rw [total_run f key_size,split_run _ 0 774656 60,split_run _ 0 774400 256,
    split_run _ 0 766720 (256*30),split_run _ 0 (256*295) (256*2700),
    batch_run _ 0 256 295,batch_run _ (0+256*295) 256 2700,batch_run _ (0+766720) 256 30]
  have at_pos (j : Col) : atD f j.val = f j := by rw [atD,dite_eq_left j.isLt]
  have hb : ∀ i : Wave, spanSum (atD f) (0+256*295+i.val*2700) 2700 =
      ∑ r, ∑ j, f (posH i r j) := by
    intro i
    rw [batch_run _ _ 45 60]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    exact at_pos (posH i r j)
  simp only [hb]
  rw [Finset.sum_comm (f := fun i r => ∑ j, f (posH i r j))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ?_ rfl) ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add];exact at_pos (posA i j)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact at_pos (posD i j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact at_pos (posI i)
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact at_pos (posO j)

end

#print axioms parts
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
