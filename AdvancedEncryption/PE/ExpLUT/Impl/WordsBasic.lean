import SigabaNeoStd.Machines.IRMachine.Basic
import PE.ExpLUT.IR

/-!
# Common facts for the word machines of the ExpLUT IRs

Bit strings and their chunks (`chunks`, `unchunk`, `natsToBits`, `bitsToNats`, `fit`) against the
tape encoding (`IR.bitsBE`, `SigabaNeo.Tape.bitsVal`). Adapted from
`SigabaNeoStd.Examples.Regev.Impl.Basic`, for the helpers of `PE.ExpLUT.IR`.
-/

namespace AdvancedEncryption.ExpLUT.Arch

open SigabaNeo SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

theorem ofBits_eq_bitsVal (bs : List Bool) : ofBits bs = bitsVal bs := ofBitsBE_eq_bitsVal bs

/-- Width-1 elements are bits. -/
theorem flatMap_bitsBE_one {xs : List ℕ} (h : ∀ x ∈ xs, x < 2) :
    xs.flatMap (IR.bitsBE 1) = natsToBits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, natsToBits, List.map_cons]
    rw [bitsBE_one (h x (by simp)), ih fun y hy => h y (by simp [hy])]
    rfl

theorem length_natsToBits (xs : List ℕ) : (natsToBits xs).length = xs.length := by
  simp [natsToBits]

theorem flatMap_bitsToNats (bs : List Bool) : (bitsToNats bs).flatMap (IR.bitsBE 1) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsToNats, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem fit_of_length {L : ℕ} {xs : List ℕ} (h : xs.length = L) : fit L xs = xs := by
  simp [fit, ← h]

theorem flatMap_take_drop (w : ℕ) (bs : List Bool) : ∀ n,
    ((List.range n).flatMap fun j => (bs.drop (j * w)).take w) = bs.take (n * w)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_take_drop w bs n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (n + 1) * w = n * w + w by ring, List.take_add]

/-- **Chunks of a bit string re-encode to the bit string.** -/
theorem unchunk_chunks {n w : ℕ} {bs : List Bool} (hl : bs.length = n * w) :
    unchunk w (chunks n w bs) = bs := by
  unfold unchunk chunks
  rw [List.flatMap_map]
  have : ∀ j ∈ List.range n, IR.bitsBE w (ofBits ((bs.drop (j * w)).take w ++
      List.replicate (w - ((bs.drop (j * w)).take w).length) false)) = (bs.drop (j * w)).take w := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hlen : ((bs.drop (j * w)).take w).length = w := by
      simp only [List.length_take, List.length_drop, hl]
      have : j * w + w ≤ n * w := by nlinarith
      omega
    rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil, ofBits_eq_bitsVal,
      bitsBE_bitsVal hlen]
  rw [List.flatMap_congr this, flatMap_take_drop, ← hl, List.take_length]

theorem length_unchunk (w : ℕ) (y : List ℕ) : (unchunk w y).length = y.length * w := by
  simp [unchunk, List.length_flatMap, IR.length_bitsBE, List.sum_replicate, mul_comm]

end AdvancedEncryption.ExpLUT.Arch
