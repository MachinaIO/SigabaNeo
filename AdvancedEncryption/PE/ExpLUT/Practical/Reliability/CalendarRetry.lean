import PE.ExpLUT.Practical.Reliability.CalendarLanes

/-! One and two-draw retry status codes with re-execution of the unchanged first draw. -/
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
variable {α β : Type}

def seek (f : ℕ → Option α) (i n : ℕ) :=
  Extension.first n fun offset => f (i+offset.val)

theorem front (f : ℕ → Option α) (i n : ℕ) :
    seek f i (n+1) = match f i with
      | some x => some x
      | none => seek f (i+1) n := by
  rw [seek,Extension.first]
  simp only [Fin.val_zero,Nat.add_zero]
  cases f i with
  | some z => rfl
  | none =>
    exact congrArg (Extension.first n) (funext fun j =>
      congrArg f (show i+j.succ.val = i+1+j.val by rw [Fin.val_succ];omega))

theorem range (f : ℕ → Option α) (i n : ℕ) :
    seek f i n = (List.range' i n).findSome? f := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [front,List.range'_succ,List.findSome?_cons,ih]
    cases f i <;> rfl

def scalar (f : ℕ → Option α) (i : ℕ) : Action ℕ α :=
  if i ≥ 128 then .abort else
  match f i with
  | none => .again (i+1)
  | some a => .done a

theorem scalar_at (f : ℕ → Option α) (i n : ℕ) (hn : i+n = 128) :
    single (scalar f) n i = seek f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [single,scalar,ite_eq_right (by omega),front]
    cases f i with
    | none => exact ih (i+1) (by omega)
    | some _ => rfl

theorem uniform (f : ℕ → Option α) :
    single (scalar f) 128 0 = (List.range 128).findSome? f := by
  rw [scalar_at _ _ _ rfl,range,List.range_eq_range']

/-- A retry code of 1 updates just the first triple. Code 2 runs
the first attempt again with its original words, then reads the new
second triple at the center determined by that first success. -/
def pair (a : ℕ → Option α) (b : α → ℕ → Option β) (p : ℕ × ℕ) : Action (ℕ × ℕ) β :=
  if p.1 ≥ 128 ∨ p.2 ≥ 128 then .abort else
  match a p.1 with
  | none => .again (p.1+1,p.2)
  | some z =>
    match b z p.2 with
    | none => .again (p.1,p.2+1)
    | some v => .done v

theorem paired_at (a : ℕ → Option α) (b : α → ℕ → Option β)
    (i j m n fuel : ℕ) (hi : i+m = 128) (hj : j+n = 128) (hf : m+n ≤ fuel) :
    single (pair a b) fuel (i,j) = (seek a i m).bind fun z => seek (b z) j n := by
  induction fuel generalizing i j m n with
  | zero => have : m = 0 := by omega
            subst m; rfl
  | succ fuel ih =>
    rw [single,pair]
    dsimp only
    cases m with
    | zero => rw [ite_eq_left (by omega)];rfl
    | succ m =>
      cases n with
      | zero =>
        rw [ite_eq_left (by omega)]
        cases seek a i (m+1) <;> rfl
      | succ n =>
        rw [ite_eq_right (by omega),front]
        cases ha : a i with
        | none => exact ih (i+1) j m (n+1) (by omega) hj (by omega)
        | some z =>
          simp only [Option.bind_some]
          rw [front]
          cases hb : b z j with
          | some v => rfl
          | none =>
            have e := ih i (j+1) (m+1) n hi (by omega) (by omega)
            rw [front,ha] at e
            exact e

theorem paired (a : ℕ → Option α) (b : α → ℕ → Option β) :
    single (pair a b) 256 (0,0) =
      (Extension.first 128 fun t => a t.val).bind fun z => Extension.first 128 fun t => b z t.val := by
  rw [paired_at _ _ _ _ 128 128 _ rfl rfl le_rfl]
  simp only [seek, zero_add]

/-- Both trial counters, including their value at exhaustion, fit in
the byte selected by the host for one and two-draw jobs. -/
theorem counters {a : ℕ} (ha : a < 128) : (UInt8.ofNat a + 1).toNat = a+1 := by
  rw [UInt8.toNat_add,UInt8.toNat_ofNat]
  change (a%256+1)%256 = _
  omega

#print axioms uniform
#print axioms paired
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
