import PE.ExpLUT.Practical.Reliability.CalendarCompact
import PE.ExpLUT.Practical.GeneratedKey

/-! Independent retry counters, unique publication and the result at every original array index. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch
variable {ι σ β : Type}
variable (op : ι → σ → Action σ β) (fuel : ℕ) (s : ι → σ)

def named (a : ι × σ) : Action (ι × σ) (ι × β) :=
  match op a.1 a.2 with
  | .abort => .abort
  | .again x => .again (a.1,x)
  | .done y => .done (a.1,y)

theorem keepIndex (i : ι) (v : σ) :
    single (named op) fuel (i,v) = (single (op i) fuel v).map (i,·) := by
  induction fuel generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [single,single]
    dsimp only [named]
    cases op i v with
    | again w => exact ih w
    | abort => rfl
    | done _ => rfl

def attach {γ : Type} (v : ι → γ) (xs : List ι) := xs.map fun i => (i,v i)

theorem serial_good (q : ι → β) (h : ∀ i, single (op i) fuel (s i) = some (q i))
    (xs : List ι) : sequence (named op) fuel (attach s xs) = some (attach q xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change sequence _ _ ((i,s i)::attach s xs) = _
    rw [sequence_cons,ih,keepIndex,h]
    rfl

theorem serial_bad (i : ι) (h : single (op i) fuel (s i) = none) (xs : List ι) (hi : i ∈ xs) :
    sequence (named op) fuel (attach s xs) = none := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    change sequence _ _ ((j,s j)::attach s xs) = _
    rw [sequence_cons,keepIndex]
    rcases List.mem_cons.mp hi with rfl|hm
    · rw [h];rfl
    · rw [ih hm]
      cases single (op j) fuel (s j) <;> rfl

/-- Every retry refers to an original job, and the emitted and
continuing indices partition the original index list. -/
theorem sweep_index {xs ys : List (ι × σ)} {zs : List (ι × β)}
    (h : sweep (named op) xs = some (ys,zs)) :
    List.Perm (ys.map Prod.fst ++ zs.map Prod.fst) (xs.map Prod.fst) := by
  induction xs generalizing ys zs with
  | nil =>
    simp only [sweep,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .refl _
  | cons a xs ih =>
    cases he : sweep (named op) xs with
    | none =>
      rw [sweep,he] at h
      cases ho : named op a <;> rw [ho] at h <;> cases h
    | some p =>
      obtain ⟨w,v⟩ := p
      have hp := ih he
      rw [sweep,he,named] at h
      cases ho : op a.1 a.2 <;> rw [ho] at h
      · cases h
      all_goals simp only [push,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      all_goals obtain ⟨rfl,rfl⟩ := h
      · exact .cons a.1 hp
      · exact List.perm_middle.trans (.cons a.1 hp)

theorem separate {xs ys : List (ι × σ)} {zs : List (ι × β)}
    (h : sweep (named op) xs = some (ys,zs)) (fresh : (xs.map Prod.fst).Nodup) :
    (ys.map Prod.fst ++ zs.map Prod.fst).Nodup :=
  (sweep_index op h).nodup_iff.mpr fresh

def phase (xs : List ι) (m : Memory (ι × σ)) :=
  launch (named op) fuel xs.length m

theorem bind_lanes [Fintype ι] (xs : List ι) (cover : ∀ i, i ∈ xs) :
    ((gather fun i => single (op i) fuel (s i)).map fun q => attach q xs) =
    sequence (named op) fuel (attach s xs) := by
  cases hy : gather (fun i => single (op i) fuel (s i)) with
  | some y =>
    exact (serial_good op fuel s y (GeneratedKey.gather_at _ hy) xs).symm
  | none =>
    by_cases bad : ∃ i, single (op i) fuel (s i) = none
    · obtain ⟨i,hi⟩ := bad
      exact (serial_bad op fuel s i hi xs (cover i)).symm
    have hs (i) : (single (op i) fuel (s i)).isSome := by
      cases he : single (op i) fuel (s i) with
      | none => exact (bad ⟨i,he⟩).elim
      | some _ => rfl
    rw [gather,dite_eq_left hs] at hy
    cases hy

theorem phase_spec [Fintype ι] (xs : List ι) (cover : ∀ i, i ∈ xs)
    {m : Memory (ι × σ)} (h : loaded m 0 (attach s xs)) :
    Same ((gather fun i => single (op i) fuel (s i)).map fun q => attach q xs)
      (phase op fuel xs m) := by
  have e := launch_correct (named op) fuel h
  rw [show (attach s xs).length = xs.length by simp [attach]] at e
  rw [bind_lanes op fuel s xs cover]
  exact e

#print axioms separate
#print axioms phase_spec
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
