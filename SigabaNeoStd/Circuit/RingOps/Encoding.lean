import SigabaNeoStd.Encode.ListBlocks
import SigabaNeoStd.Circuit.RingOps.Component

/-! # Canonical coefficients and slices of consecutive ring elements -/

namespace SigabaNeo.Circuit.RingOps

open Cslib

@[simp] theorem length_rcoefs (N K : ℕ) (a : RR N K) : (rcoefs N K a).length = N := by
  simp [rcoefs]

theorem rcoefs_lt (N K : ℕ) (a : RR N K) : ∀ y ∈ rcoefs N K a, y < 2 ^ K := by
  intro y hy
  simp only [rcoefs, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem length_rlist (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N := by
  simp [rlist, List.length_flatMap, Nat.mul_comm]

theorem rlist_lt (N K n : ℕ) (f : ℕ → RR N K) : ∀ y ∈ rlist N K n f, y < 2 ^ K := by
  intro y hy
  simp only [rlist, List.mem_flatMap] at hy
  obtain ⟨r, -, hr⟩ := hy
  exact rcoefs_lt N K _ y hr

theorem sampleCoefs_lt (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    ∀ y ∈ sampleCoefs N K n c f cs, y < 2 ^ K := by
  intro y hy
  simp only [sampleCoefs, List.mem_map] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem length_sampleCoefs (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    (sampleCoefs N K n c f cs).length = n * N := by
  simp [sampleCoefs]

theorem neZero_modQ {K : ℕ} (hK : 0 < K) : NeZero (modQ K) :=
  ⟨by have := Nat.one_lt_two_pow (n := K) (by omega); simp only [modQ]; omega⟩

theorem relem_take {N K m : ℕ} (hm : N ≤ m) (Y : List ℕ) : relem N K (Y.take m) = relem N K Y := by
  apply Negacyclic.ext
  funext i
  simp only [relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_take,
    show (i : ℕ) < m by omega, ite_true]

theorem relems_take {N K : ℕ} (Y : List ℕ) {r m : ℕ} (hr : (r + 1) * N ≤ m) :
    relems N K (Y.take m) r = relems N K Y r := by
  rw [relems, relems, List.drop_take, relem_take]
  rw [Nat.succ_mul] at hr
  omega

theorem relem_append {N K : ℕ} (xs ys : List ℕ) (h : N ≤ xs.length) :
    relem N K (xs ++ ys) = relem N K xs := by
  apply Negacyclic.ext
  funext i
  simp only [relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show (i : ℕ) < xs.length by omega)]

theorem relem_nil (N K : ℕ) : relem N K [] = 0 := by
  apply Negacyclic.ext
  funext i
  simp [relem]

section

variable {N K : ℕ}

@[simp] theorem rlist_zero' (f : ℕ → RR N K) : rlist N K 0 f = [] := by simp [rlist]

theorem rlist_add (n m : ℕ) (f : ℕ → RR N K) :
    rlist N K (n + m) f = rlist N K n f ++ rlist N K m (fun r => f (n + r)) := by
  simp only [rlist, List.range_add, List.flatMap_append, List.flatMap_map]

theorem rlist_congr {n : ℕ} {f g : ℕ → RR N K} (h : ∀ r < n, f r = g r) :
    rlist N K n f = rlist N K n g := by
  simp only [rlist]
  exact List.flatMap_congr fun r hr => by rw [h r (List.mem_range.mp hr)]

theorem rlist_of_getD (N K : ℕ) {n : ℕ} {f : ℕ → RR N K} {l : List (RR N K)}
    (hl : l.length = n) (h : ∀ i < n, f i = l.getD i 0) :
    rlist N K n f = l.flatMap (rcoefs N K) := by
  subst n
  refine (rlist_congr h).trans ?_
  simpa only [rlist, List.flatMap_map] using
    congrArg (fun xs => xs.flatMap (rcoefs N K)) (SigabaNeo.Encode.map_range_getD l 0)

theorem rlist_succ' (n : ℕ) (f : ℕ → RR N K) :
    rlist N K (n + 1) f = rlist N K n f ++ rcoefs N K (f n) := by
  rw [rlist_add]; simp [rlist]

theorem drop_rlist {n o : ℕ} (f : ℕ → RR N K) (h : o ≤ n) :
    (rlist N K n f).drop (o * N) = rlist N K (n - o) (fun r => f (o + r)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rlist_add, List.drop_left' (by simp), Nat.add_sub_cancel_left]

theorem take_rlist {n m : ℕ} (f : ℕ → RR N K) (h : m ≤ n) :
    (rlist N K n f).take (m * N) = rlist N K m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rlist_add, List.take_left' (by simp)]

/-- **A slice at ring boundaries.** -/
theorem slice_rlist {n o m : ℕ} (f : ℕ → RR N K) (h : o + m ≤ n) :
    ((rlist N K n f).drop (o * N)).take (m * N) = rlist N K m (fun r => f (o + r)) := by
  rw [drop_rlist f (by omega), take_rlist _ (by omega)]

theorem relem_rcoefs_append (hK : 0 < K) (a : RR N K) (ys : List ℕ) :
    relem N K (rcoefs N K a ++ ys) = a := by
  have := neZero_modQ hK
  apply Negacyclic.ext
  funext i
  have hq : (a.coeffs i).val < 2 ^ K := (ZMod.val_lt _).trans_le (Nat.sub_le _ _)
  simp only [relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show (i : ℕ) < (rcoefs N K a).length by simp)]
  simp [rcoefs, Nat.mod_eq_of_lt hq]

theorem relem_rcoefs (hK : 0 < K) (a : RR N K) : relem N K (rcoefs N K a) = a := by
  simpa using relem_rcoefs_append hK a []

/-- **The Components read back the ring elements.** -/
theorem relems_rlist (hK : 0 < K) {n r : ℕ} (f : ℕ → RR N K) (hr : r < n) :
    relems N K (rlist N K n f) r = f r := by
  unfold relems
  rw [drop_rlist f hr.le]
  obtain ⟨m, hm⟩ : ∃ m, n - r = m + 1 := ⟨n - r - 1, by omega⟩
  rw [hm, show m + 1 = 1 + m by omega, rlist_add]
  simp only [rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Nat.add_zero]
  exact relem_rcoefs_append hK _ _

end

theorem rlist_one (N K : ℕ) (a : RR N K) : rcoefs N K a = rlist N K 1 (fun _ => a) := by
  simp [rlist]

theorem rcoefs_zero (N K : ℕ) : rcoefs N K 0 = List.replicate N 0 := by
  simp [rcoefs, List.ofFn_const]

theorem rlist_zero (N K L : ℕ) : rlist N K L (fun _ => 0) = List.replicate (L * N) 0 := by
  induction L with
  | zero => simp [rlist]
  | succ L ih =>
    rw [rlist_add, ih, ← rlist_one, rcoefs_zero, ← List.replicate_add, Nat.succ_mul]

end SigabaNeo.Circuit.RingOps
