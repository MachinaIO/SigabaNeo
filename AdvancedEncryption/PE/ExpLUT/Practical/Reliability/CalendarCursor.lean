import PE.ExpLUT.Practical.Reliability.CalendarScalar

/-! A finite simulation of the indexed five-candidate cursor including the signed inclusive cutoff. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
/- Independent fixed slots for the extension candidates. The cursor is
local to one coefficient, including after any queue compaction. -/
namespace Cursor

def outside (lim : ℕ) (z : ℤ) := z < -(lim:ℤ) ∨ (lim:ℤ) < z
instance (lim : ℕ) (z : ℤ) : Decidable (outside lim z) := by unfold outside; infer_instance
theorem outside_iff (lim : ℕ) (z : ℤ) : outside lim z ↔ lim < z.natAbs := by
  unfold outside
  omega

def cut (lim : ℕ) : Option ℤ → Option ℤ
  | none => none
  | some z => if outside lim z then none else some z

def keep {α} (u v : Option α) := match u with
  | some z => some z
  | none => v

/-- Exhaustion is different from an invalid read or arithmetic failure.
On an accepted tail point, skip the rest of this candidate immediately. -/
def run (lim count : ℕ) (probe : ℕ → Option (Option ℤ)) : ℕ → ℕ → Option (Option ℤ)
  | 0, cursor => if 128*count ≤ cursor then some none else none
  | fuel+1, cursor =>
    if 128*count ≤ cursor then some none else
    match probe cursor with
    | none => none
    | some none => run lim count probe fuel (cursor+1)
    | some (some z) =>
      if outside lim z then run lim count probe fuel ((cursor/128+1)*128)
      else some (some z)

def column (lim : ℕ) (f : ℕ → ℕ → Option ℤ) (c : ℕ) :=
  cut lim (Extension.first 128 fun t => f c t.val)

variable (lim count : ℕ) (probe : ℕ → Option (Option ℤ)) (f : ℕ → ℕ → Option ℤ)

theorem exhausted {u : ℕ} (hu : 128*count ≤ u) (fuel : ℕ) :
    run lim count probe fuel u = some none := by
  cases fuel <;> rw [run,ite_eq_left hu]

theorem cursor {c t : ℕ} (ht : t < 128) :
    (c*128+t)/128 = c ∧ (c*128+t)%128 = t := by omega

/-- Refinement of a partially used candidate, including the case that
a previous rejection has just used up the 128th triple. -/
theorem partial_candidate {c : ℕ} {tail : Option ℤ} (hc : c < count)
    (read : ∀ t < 128, probe (c*128+t) = some (f c t))
    (next : ∀ fuel, 128*(count-(c+1)) ≤ fuel →
      run lim count probe fuel ((c+1)*128) = some tail)
    (m t fuel : ℕ) (hm : t+m = 128) (hb : m + 128*(count-(c+1)) ≤ fuel) :
    run lim count probe fuel (c*128+t) =
      some (keep (cut lim (Extension.first m fun i => f c (t+i.val))) tail) := by
  induction m generalizing t fuel with
  | zero =>
    rw [show c*128+t = (c+1)*128 by omega,next fuel (by omega)]
    rfl
  | succ m ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ht : t < 128 := by omega
      rw [run,ite_eq_right (by omega : ¬128 * count ≤ c*128+t),read t ht,Extension.first]
      simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
      cases he : f c t with
      | none =>
        rw [show c*128+t+1 = c*128+(t+1) by omega,ih (t+1) fuel (by omega) (by omega)]
        simp only [show ∀ i : ℕ, t+1+i = t+(i+1) from by omega]
      | some z =>
        simp only [cut]
        by_cases hx : outside lim z
        · simp only [hx,↓reduceIte,keep,(cursor (c := c) ht).1,next fuel (by omega)]
        · simp only [hx,↓reduceIte,keep]

theorem suffix (read : ∀ c < count, ∀ t < 128, probe (c*128+t) = some (f c t))
    (n c fuel : ℕ) (hc : c+n = count) (hb : 128*n ≤ fuel) :
    run lim count probe fuel (c*128) =
      some (Extension.first n fun i => column lim f (c+i.val)) := by
  induction n generalizing c fuel with
  | zero => exact exhausted lim count probe (by omega) fuel
  | succ n ih =>
    have hk : c < count := by omega
    have tail := partial_candidate lim count probe f
      (tail := Extension.first n fun i => column lim f (c+1+i.val)) hk (read c hk)
      (fun x hx => ih (c+1) x (by omega) (by omega)) 128 0 fuel rfl (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at tail
    rw [tail,Extension.first]
    simp only [Fin.val_zero,Fin.val_succ,show ∀ i : ℕ, c+1+i = c+(i+1) from by omega]
    rfl

theorem exact_run (read : ∀ c < count, ∀ t < 128, probe (c*128+t) = some (f c t)) :
    run lim count probe (128*count) 0 =
      some (Extension.first count fun i => column lim f i.val) := by
  simpa only [Nat.zero_mul,Nat.zero_add] using suffix lim count probe f read count 0
    (128*count) (by omega) le_rfl

theorem counters {u : ℕ} (hu : u < 128*5) :
    u+1 < 2^16 ∧ (u/128+1)*128 < 2^16 ∧
    u < (u/128+1)*128 ∧ (u/128+1)*128 ≤ 640 := by omega

#print axioms exact_run
#print axioms counters
end Cursor

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
