import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass1Blocks

/-!
# The read pass with output queues

The machine of the read pass does not build the registers of the pure model `p1`: it shifts every
bit it reads into an output tape. This file restates `p1` in that form: the maps `mE`, `mB` (one
entry, one value) act on the pair of the rotated cell word and the output tape, and their iterates
are the readers `readEs`, `readBs`, `readBlocks` of `Spec.lean` with the registers shifted into the
output (`qd`).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass1

/-! ### Entries and values -/

/-- One entry, its bits shifted into the output. -/
def mE (K : ℕ) (x : List Bool × List Bool) : List Bool × List Bool :=
  ((readE K x.1).2, qd x.2 (readE K x.1).1)

/-- One value, its bits shifted into the output. -/
def mB (K : ℕ) (x : List Bool × List Bool) : List Bool × List Bool :=
  ((readB K x.1).2, qd x.2 (readB K x.1).1)

theorem length_readE (K : ℕ) (c : List Bool) : (readE K c).1.length = K := by
  simp only [readE, rd3_eq, gstep_iter_v, length_gbits]

theorem length_readB (K : ℕ) (c : List Bool) : (readB K c).1.length = K := by
  simp only [readB, rd1_eq, gstep_iter_v, length_gbits]

/-- The machine's entry: `K` slots on the output tape `v`, then past the closing cells. -/
theorem entry_eq (K : ℕ) (c v : List Bool) :
    (rotL 8 (rd3^[K] ⟨true, c, v⟩).c, (rd3^[K] ⟨true, c, v⟩).v) = mE K (c, v) := by
  simp only [mE, readE, rd3_eq]
  rw [gstep_iter, gstep_iter_v, gstep_iter (v := List.replicate K false)]

/-- The machine's entry on a blank output tape. -/
theorem entry_nil (K : ℕ) (c : List Bool) :
    (rotL 8 (rd3^[K] ⟨true, c, []⟩).c, (rd3^[K] ⟨true, c, []⟩).v) = ((readE K c).2, []) := by
  rw [entry_eq]; simp [mE, qd_nil_left]

theorem value_eq (K : ℕ) (c v : List Bool) :
    (rotL 2 (rd1^[K] ⟨true, c, v⟩).c, (rd1^[K] ⟨true, c, v⟩).v) = mB K (c, v) := by
  simp only [mB, readB, rd1_eq]
  rw [gstep_iter, gstep_iter_v, gstep_iter (v := List.replicate K false)]

theorem mE_iter (K : ℕ) : ∀ (n : ℕ) (c v : List Bool),
    (mE K)^[n] (c, v) = ((readEs K n c).2, qd v (readEs K n c).1.flatten)
  | 0, c, v => by simp [readEs, qd_nil_right]
  | n + 1, c, v => by
    rw [Function.iterate_succ_apply, mE, mE_iter K n]
    simp [readEs, qd_qd]

theorem mB_iter (K : ℕ) : ∀ (n : ℕ) (c v : List Bool),
    (mB K)^[n] (c, v) = ((readBs K n c).2, qd v (readBs K n c).1.flatten)
  | 0, c, v => by simp [readBs, qd_nil_right]
  | n + 1, c, v => by
    rw [Function.iterate_succ_apply, mB, mB_iter K n]
    simp [readBs, qd_qd]

theorem readE_iter (K : ℕ) : ∀ (n : ℕ) (c : List Bool),
    (fun c => (readE K c).2)^[n] c = (readEs K n c).2
  | 0, c => by simp [readEs]
  | n + 1, c => by rw [Function.iterate_succ_apply, readE_iter K n]; rfl

/-! ### Rows and blocks -/

/-- Row `0` of a ring element, its entries shifted into the output. -/
def mR (K N : ℕ) (x : List Bool × List Bool) : List Bool × List Bool :=
  (rotL 4 ((mE K)^[N] x).1, ((mE K)^[N] x).2)

theorem mR_eq (K N : ℕ) (c v : List Bool) :
    mR K N (c, v) = ((readRow K N c).2, qd v (readRow K N c).1.flatten) := by
  simp [mR, mE_iter, readRow]

/-- A row read without output. -/
def mD (K N : ℕ) (c : List Bool) : List Bool := rotL 4 ((fun c => (readE K c).2)^[N] c)

theorem mD_eq (K N : ℕ) (c : List Bool) : mD K N c = (readRow K N c).2 := by
  simp [mD, readE_iter, readRow]

/-- A ring element: row `0`, then `N - 1` rows without output. -/
def mBl (K N : ℕ) (x : List Bool × List Bool) : List Bool × List Bool :=
  ((mD K N)^[N - 1] (mR K N x).1, (mR K N x).2)

theorem mBl_eq (K N : ℕ) (c v : List Bool) :
    mBl K N (c, v) = ((readBlock K N c).2, qd v (readBlock K N c).1.flatten) := by
  have e : mD K N = fun c => (readRow K N c).2 := funext (mD_eq K N)
  simp [mBl, mR_eq, readBlock, e]

theorem mBl_iter (K N : ℕ) : ∀ (m : ℕ) (c v : List Bool),
    (mBl K N)^[m] (c, v) =
      ((readBlocks K N m c).2, qd v ((readBlocks K N m c).1.map List.flatten).flatten)
  | 0, c, v => by simp [readBlocks, qd_nil_right]
  | m + 1, c, v => by
    rw [Function.iterate_succ_apply, mBl_eq, mBl_iter K N m]
    simp [readBlocks, qd_qd]

theorem mB_iter_mul (K N m : ℕ) (c v : List Bool) :
    (fun x => (mB K)^[N] x)^[m] (c, v) =
      ((readBs K (m * N) c).2, qd v (readBs K (m * N) c).1.flatten) := by
  rw [← mB_iter, Nat.mul_comm, Function.iterate_mul]

/-! ### Lengths -/

theorem length_readEs (K : ℕ) : ∀ (n : ℕ) (c : List Bool), (readEs K n c).1.flatten.length = n * K
  | 0, c => by simp [readEs]
  | n + 1, c => by
    simp [readEs, length_readE, length_readEs K n]; ring

theorem length_readBs (K : ℕ) : ∀ (n : ℕ) (c : List Bool), (readBs K n c).1.flatten.length = n * K
  | 0, c => by simp [readBs]
  | n + 1, c => by
    simp [readBs, length_readB, length_readBs K n]; ring

theorem length_readBlocks (K N : ℕ) : ∀ (m : ℕ) (c : List Bool),
    ((readBlocks K N m c).1.map List.flatten).flatten.length = m * (N * K)
  | 0, c => by simp [readBlocks]
  | m + 1, c => by
    simp only [readBlocks, List.map_cons, List.flatten_cons, List.length_append,
      length_readBlocks K N m]
    simp only [readBlock, readRow, length_readEs]; ring

/-- **The read pass with output queues**: the outputs of `p1` from blank-padded output tapes. -/
theorem p1_eq (m N K : ℕ) (cl : List Bool) :
    let x := (mBl K N)^[m] (cl, List.replicate (m * N * K) false)
    let y := (fun x => (mB K)^[N] x)^[m] (rotL 2 x.1, List.replicate (m * N * K) false)
    x.2 = ((p1 m N K cl).1.map List.flatten).flatten ∧ y.2 = (p1 m N K cl).2.flatten := by
  simp only [mBl_iter, mB_iter_mul, p1]
  refine ⟨qd_replicate _ ?_, qd_replicate _ ?_⟩
  · rw [length_readBlocks]; ring
  · rw [length_readBs]

end Pass1

end SigabaNeo.ComponentMachines.RingParser
