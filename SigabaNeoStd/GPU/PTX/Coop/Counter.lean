import SigabaNeoStd.GPU.PTX.Block.Output
import SigabaNeoStd.GPU.PTX.Block.Warps

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! A cooperative grid reuses a single ABI status word. CTA zero
adds a bias. For every permutation of arrivals, the high bit changes
exactly at the last atomic addition, and two changes restore zero. -/

variable {n : ℕ} [NeZero n] {h live : Bool} {c d : Fin n} {v : ℕ}

def base (high : Bool) : ℕ := if high then 2^31 else 0

def delta (c : Fin n) : ℕ := if c = 0 then 2147483649 - n else 1

def Sense (high : Bool) (v : ℕ) := v < 2^32 ∧ (v < 2^31 ↔ high = false)

def counter (high live : Bool) (a : Finset (Fin n)) : ℕ :=
  (base high + if live then a.card + (if 0 ∈ a then 2^31-n else 0) else 0) % 2^32

def advance (live h : Bool) := if live then !h else h

def Has (m : Mem) (v : ℕ) := ∀ j < 4, m (.heap 5 j) = .num (bits v (8*j) 8)

theorem Has.same {m m' : Mem} (h : Has m v) (keep : ∀ l, stat l → m l = m' l) : Has m' v :=
  fun j hj => (keep (.heap 5 j) ⟨j,hj,by simp⟩).symm.trans (h j hj)

theorem counter_empty (live h : Bool) : counter h live (∅ : Finset (Fin n)) = base h := by
  cases live <;> cases h <;> simp [counter,base]

theorem counter_full (hmax : n < 2^31) (live h : Bool) :
    counter h live (Finset.univ : Finset (Fin n)) = base (advance live h) := by
  cases live <;> cases h <;> simp [counter,base,advance] <;> omega

theorem counter_sense (hmax : n < 2^31) (live h : Bool) {a : Finset (Fin n)}
    (ne : a ≠ Finset.univ) : Sense h (counter h live a) := by
  have lt : a.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)
  have small : (if live then a.card + (if 0 ∈ a then 2^31 - n else 0) else 0) < 2^31 := by
    split_ifs <;> omega
  unfold counter Sense
  rw [Nat.mod_eq_of_lt (by unfold base;split <;> omega)]
  cases h
  · exact ⟨by change 0 + _ < 2^32;omega, iff_of_true (by rw [show base false = 0 by rfl,Nat.zero_add];exact small) rfl⟩
  · rw [show base true = 2^31 by rfl]
    exact ⟨by omega, iff_of_false (by omega) (by decide)⟩

theorem delta_bound (c : Fin n) : delta c < 2^32 := by unfold delta;split <;> omega

theorem counter_insert (hmax : n < 2^31) (live h : Bool) {a : Finset (Fin n)} (hc : c ∉ a) :
    counter h live (insert c a) =
    if live then (counter h live a + delta c) % 2^32 else counter h live a := by
  cases live
  · rfl
  · simp only [counter,↓reduceIte,Finset.card_insert_of_notMem hc,Finset.mem_insert,Nat.mod_add_mod]
    apply congrArg (· % 2^32)
    by_cases e : c = 0
    · subst c
      simp only [hc,or_false,↓reduceIte,delta];omega
    · simp only [Ne.symm e,false_or,delta,e,↓reduceIte]
      omega

end PtxSym.Block.Coop
