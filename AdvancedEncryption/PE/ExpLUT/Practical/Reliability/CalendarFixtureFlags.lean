import PE.ExpLUT.Practical.Reliability.CalendarFixtureDraw
import PE.ExpLUT.Practical.Reliability.CalendarFixturePair

/-! Atomic OR order, saturation, and the separate per-call bound on the fallback counter in the generated path. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

namespace Flags
variable {ι α : Type} {xs ys : List ι}

/-- Order of atomic modifications to flags[0]. A cutoff contributes
one and exhaustion contributes two. Successful lanes make no change. -/
def update (flag : ι → ℕ) (w : ℕ) (i : ι) := w ||| flag i

def combine (flag : ι → ℕ) (xs : List ι) := xs.foldl (update flag) 0

theorem perm (flag : ι → ℕ) (he : xs.Perm ys) :
    combine flag xs = combine flag ys := by
  refine List.Perm.foldl_eq' he ?_ 0
  intro a _ b _ x
  rw [update,update,update,update,Nat.or_assoc,Nat.or_assoc,Nat.or_comm (flag a)]

theorem clear (flag : ι → ℕ) (xs : List ι) (w : ℕ) :
    xs.foldl (update flag) w = 0 ↔ w = 0 ∧ ∀ i ∈ xs, flag i = 0 := by
  induction xs generalizing w with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih,update,Nat.or_eq_zero_iff]
    simp [and_assoc]

theorem two (flag : ι → ℕ) (xs : List ι) (h : ∀ i, flag i < 4) {w : ℕ} (hw : w<4) :
    xs.foldl (update flag) w < 4 := by
  induction xs generalizing w with
  | nil => exact hw
  | cons i xs ih => exact ih (Nat.or_lt_two_pow (n:=2) hw (h i))

theorem increment (n : ℕ) (h : n ≤ 60*32768)
    (f : Fin n → ℕ) (hf : ∀ i, f i ≤ 4) (order : List (Fin n)) (ho : order.Nodup) :
    (order.map f).sum ≤ 4*n ∧ (order.map f).sum < 2^31 := by
  have hn : order.length ≤ n := by
    have hm := order.toFinset.card_le_univ
    rwa [List.toFinset_card_of_nodup ho,Fintype.card_fin] at hm
  have he := (order.map f).sum_le_length_nsmul 4 (fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hf i)
  rw [List.length_map,smul_eq_mul] at he
  omega

def reason (cut : ι → Bool) (f : ι → Option α) (i : ι) :=
  if (f i).isSome then 0 else if cut i then 1 else 2

theorem small (cut : ι → Bool) (f : ι → Option α) (xs : List ι) :
    combine (reason cut f) xs < 4 := by
  refine two _ _ ?_ (by decide)
  intro i;unfold reason;split_ifs <;> decide

theorem pending (cut : ι → Bool) (f : ι → Option α) (full : ∀ i, i ∈ xs) :
    combine (reason cut f) xs = 0 ↔ ∀ i, (f i).isSome := by
  rw [combine,clear]
  simp only [true_and]
  constructor
  · intro h i
    have he := h i (full i)
    by_contra hn
    rw [reason,ite_eq_right hn] at he
    split at he <;> contradiction
  · intro h i _
    rw [reason,ite_eq_left (h i)]

#print axioms perm
#print axioms increment
#print axioms pending
end Flags

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
