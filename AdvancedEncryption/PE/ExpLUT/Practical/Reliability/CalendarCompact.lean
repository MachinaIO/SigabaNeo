import PE.ExpLUT.Practical.Reliability.CalendarBatch

/-! Forward compaction of active lanes preserves all unread slots and the whole published result. -/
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
variable {σ β : Type}

/-- A slot consists of the original index, the current words and the
cursor for that index. Memory outside the active interval is arbitrary. -/
abbrev Memory (σ : Type) := ℕ → σ
abbrev Compacted (σ β : Type) := ℕ × Memory σ × List β

def loaded (m : Memory σ) : ℕ → List σ → Prop
  | _, [] => True
  | i, x::xs => m i = x ∧ loaded m (i+1) xs

theorem untouched {m : Memory σ} {i j : ℕ} {xs : List σ} (h : loaded m i xs)
    (hj : j < i) (y : σ) : loaded (Function.update m j y) i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    rw [loaded] at h ⊢
    rw [Function.update_of_ne hj.ne']
    exact ⟨h.1, ih h.2 (Nat.lt_succ_of_lt hj)⟩

def publish (z : β) (s : Option (Compacted σ β)) :=
  s.map fun p => (p.1,p.2.1,z::p.2.2)

/-- One in-place scan after the jobs report their statuses. Read slot i
before writing the next surviving lane into slot j, including j = i. -/
def compact (f : σ → Action σ β) : ℕ → ℕ → ℕ → Memory σ → Option (Compacted σ β)
  | 0, _, j, m => some (j,m,[])
  | n+1, i, j, m =>
    match f (m i) with
    | .abort => none
    | .done z => publish z (compact f n (i+1) j m)
    | .again y => compact f n (i+1) (j+1) (Function.update m j y)

inductive Saved (m : Memory σ) (j : ℕ) :
    Option (List σ × List β) → Option (Compacted σ β) → Prop
  | abort : Saved m j none none
  | active (xs : List σ) (ys : List β) (m' : Memory σ)
      (before : ∀ k, k < j → m' k = m k) (valid : loaded m' j xs) :
      Saved m j (some (xs,ys)) (some (j+xs.length,m',ys))

theorem Saved.done {m : Memory σ} {j : ℕ} {s : Option (List σ × List β)} {q}
    (h : Saved m j s q) (z : β) : Saved m j (push (.done z) s) (publish z q) := by
  cases h with
  | abort => exact .abort
  | active a b v he hv => exact .active a (z::b) v he hv

theorem Saved.again {m : Memory σ} {j : ℕ} {s : Option (List σ × List β)} {q y}
    (h : Saved (Function.update m j y) (j+1) s q) : Saved m j (push (.again y) s) q := by
  cases h with
  | abort => exact .abort
  | active a b v he hv =>
    rw [show j+1+a.length = j+(y::a).length by simp;omega]
    refine .active (y::a) b v ?_ ?_
    · exact fun k hk => (he k (Nat.lt_succ_of_lt hk)).trans (Function.update_of_ne hk.ne _ _)
    · rw [loaded,he j (by omega),Function.update_self]
      exact ⟨rfl,hv⟩

theorem packed (f : σ → Action σ β) {xs : List σ} {m : Memory σ} {i j : ℕ}
    (h : loaded m i xs) (hj : j ≤ i) :
    Saved m j (sweep f xs) (compact f xs.length i j m) := by
  induction xs generalizing i j m with
  | nil => exact .active [] [] m (fun _ _ => rfl) trivial
  | cons x xs ih =>
    rw [loaded] at h
    rw [List.length_cons,compact,sweep,h.1]
    cases f x with
    | abort => exact .abort
    | done b => exact (ih h.2 (Nat.le_succ_of_le hj)).done b
    | again y =>
      exact Saved.again (ih (untouched h.2 (Nat.lt_succ_of_le hj) y) (Nat.succ_le_succ hj))

def launch (f : σ → Action σ β) : ℕ → ℕ → Memory σ → Option (List β)
  | 0, n,_ => if n = 0 then some [] else none
  | fuel+1, n,m => (compact f n 0 0 m).bind fun p =>
      (launch f fuel p.1 p.2.1).map (p.2.2 ++ ·)

theorem launch_eq (f : σ → Action σ β) (fuel : ℕ) {xs : List σ} {m : Memory σ}
    (h : loaded m 0 xs) :
    launch f fuel xs.length m = parallel f fuel xs := by
  induction fuel generalizing xs m with
  | zero => cases xs <;> simp [launch,parallel]
  | succ fuel ih =>
    rw [launch,parallel,collect]
    have hs := packed f h (Nat.le_refl 0)
    generalize sweep f xs = s, compact f xs.length 0 0 m = q at hs ⊢
    cases hs with
    | abort => rfl
    | active a b v _ hv => simp only [Option.bind_some,zero_add,ih hv]

theorem launch_correct (f : σ → Action σ β) (fuel : ℕ) {xs : List σ} {m : Memory σ}
    (h : loaded m 0 xs) : Same (sequence f fuel xs) (launch f fuel xs.length m) := by
  rw [launch_eq f fuel h]
  exact equivalent _ _ _

#print axioms packed
#print axioms launch_correct
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
