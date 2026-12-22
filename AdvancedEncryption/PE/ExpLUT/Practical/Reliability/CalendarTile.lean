import PE.ExpLUT.Practical.Reliability.CalendarPublish

/-! Calendar tiles of 131072 jobs, including the partial tail and exhaustion anywhere in the batch. -/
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

def start {α : Type} (xs : List α) (d : α) : Memory α :=
  fun i => xs[i]?.getD d

theorem prepared {α : Type} (xs : List α) (d : α) :
    loaded (start xs d) 0 xs := by
  have aux (l : List α) (m : Memory α) (i : ℕ) (h : ∀ k, m (i+k) = l[k]?.getD d) :
      loaded m i l := by
    induction l generalizing i with
    | nil => trivial
    | cons x xs ih =>
      rw [loaded]
      refine ⟨h 0,ih (i+1) ?_⟩
      intro k
      rw [show i+1+k=i+(k+1) by omega,h,List.getElem?_cons_succ]
  exact aux xs _ 0 fun k => by rw [zero_add]; rfl

def tile (f : σ → Action σ β) (fuel : ℕ) (xs : List σ) : Option (List β) :=
  match xs with
  | [] => some []
  | x::ys => launch f fuel (x::ys).length (start (x::ys) x)

def join (l r : Option (List β)) := l.bind fun a => r.map (a ++ ·)

theorem combine {a b c d : Option (List β)} (h : Same a b) (g : Same c d) :
    Same (join a c) (join b d) := by
  cases h with
  | none => exact .none
  | some t =>
    cases g with
    | none => exact .none
    | some u => exact .some (t.append u)

variable (f : σ → Action σ β) (fuel : ℕ)

theorem tile_spec (xs : List σ) : Same (sequence f fuel xs) (tile f fuel xs) := by
  cases xs with
  | nil => exact .some (.refl _)
  | cons x xs => exact launch_correct f fuel (prepared (x::xs) x)

theorem distribute (xs ys : List σ) :
    sequence f fuel (xs ++ ys) = join (sequence f fuel xs) (sequence f fuel ys) := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    cases sequence f fuel ys <;> rfl
  | cons x xs ih =>
    rw [List.cons_append,sequence_cons,sequence_cons,ih]
    cases single f fuel x <;> cases sequence f fuel xs <;>
      cases sequence f fuel ys <;> rfl

/-- Each tile's output indices remain global. The two lists of
completions are concatenated only if both tiles can be published. -/
def pages (cap : ℕ) : ℕ → List σ → Option (List β)
  | 0,xs => if xs.isEmpty then some [] else none
  | n+1,xs =>
    if xs.isEmpty then some [] else
      join (tile f fuel (xs.take cap)) (pages cap n (xs.drop cap))

theorem pages_spec (cap n : ℕ) (xs : List σ) (hn : xs.length ≤ n*cap) :
    Same (sequence f fuel xs) (pages f fuel cap n xs) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using hn
    subst xs
    exact .some (.refl _)
  | succ n ih =>
    rw [pages]
    by_cases h : xs = []
    · subst xs; exact .some (.refl _)
    rw [ite_eq_right (by simpa using h)]
    have ht : (xs.drop cap).length ≤ n*cap := by
      rw [List.length_drop]; rw [Nat.succ_mul] at hn; omega
    have he := combine (tile_spec f fuel (xs.take cap)) (ih (xs.drop cap) ht)
    rw [← distribute,List.take_append_drop] at he
    exact he

def pageSize := 4*32768
def count (n : ℕ) := (n+pageSize-1)/pageSize

theorem count_bound (n : ℕ) : n ≤ count n * pageSize := by unfold count pageSize; omega

variable [DecidableEq ι] [Fintype ι] (op : ι → σ → Action σ β) (s : ι → σ)

def tiled (xs : List ι) :=
  scatter (pages (named op) fuel pageSize (count xs.length) (attach s xs))

theorem result (xs : List ι) (cover : ∀ i, i ∈ xs) :
    tiled fuel op s xs = gather (fun i => single (op i) fuel (s i)) := by
  apply scatter_eq cover
  have he := pages_spec (named op) fuel pageSize (count xs.length) (attach s xs)
    (by rw [attach,List.length_map];exact count_bound _)
  rw [bind_lanes op fuel s xs cover]
  exact he

#print axioms result
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
