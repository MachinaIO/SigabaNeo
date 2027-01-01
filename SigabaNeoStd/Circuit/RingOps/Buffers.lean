import SigabaNeoStd.Circuit.RingOps.Encoding
import SigabaNeoStd.Circuit.Run.Safe
import SigabaNeoStd.Circuit.Run.Update

/-! # Reads and writes at ring element boundaries -/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit SigabaNeo.Circuit.Run Cslib

section

variable {N K : ℕ}

/-- **A write at ring boundaries.** -/
theorem wr_rlist {n o m : ℕ} (f g : ℕ → RR N K) (h : o + m ≤ n) :
    wr (rlist N K n f).toArray (o * N) (rlist N K m g) = (rlist N K n (upd f o m g)).toArray := by
  obtain ⟨k, rfl⟩ : ∃ k, n = o + m + k := ⟨n - (o + m), by omega⟩
  simp only [wr, length_rlist]
  rw [take_rlist f (by omega), show o * N + m * N = (o + m) * N by rw [Nat.add_mul],
    drop_rlist f le_self_add, Nat.add_sub_cancel_left, rlist_add, rlist_add o]
  congr 2
  · congr 1
    · exact rlist_congr fun r hr => (upd_out f g (Or.inl hr)).symm
    · exact rlist_congr fun r hr => by rw [upd_at (by omega) (by omega)]; congr 1; omega
  · exact rlist_congr fun r _ => (upd_out f g (Or.inr (by omega))).symm

/-- Writing `n` ring elements into a list of ring elements. -/
theorem rlist_write {N K L o n : ℕ} (f g : ℕ → RR N K) (h : o + n ≤ L) :
    (rlist N K L f).take (o * N) ++ rlist N K n g ++
      (rlist N K L f).drop (o * N + (rlist N K n g).length) = rlist N K L (upd f o n g) := by
  simpa only [wr, List.toList_toArray] using congrArg Array.toList (wr_rlist f g h)

/-- A whole buffer written. -/
theorem wr_rlist_all {n : ℕ} (f g : ℕ → RR N K) :
    wr (rlist N K n f).toArray 0 (rlist N K n g) = (rlist N K n g).toArray := by
  rw [wr_all _ _ (by simp)]

end

/-! ### Stores holding ring elements -/

/-- The buffer `b` of the store holds the `n` ring elements `f`. -/
def HasR (N K : ℕ) (s : Store) (b : String) (n : ℕ) (f : ℕ → RR N K) : Prop :=
  s.lookup b = some (rlist N K n f).toArray

theorem hasR_congr {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f g : ℕ → RR N K}
    (h : HasR N K s b n f) (hfg : ∀ r < n, f r = g r) : HasR N K s b n g := by
  unfold HasR at *; rw [h, rlist_congr hfg]

/-- **The elements a reference reads** from a buffer of ring elements, at a ring boundary. -/
theorem rdRef_hasR {N K : ℕ} {κ : ℕ} {s : Store} {env : String → ℕ} {r : Ref} {n o m : ℕ}
    {f : ℕ → RR N K} (h : HasR N K s r.buf n f) (hi : r.idx.eval κ env = o * N) (hom : o + m ≤ n) :
    rdRef κ s env r (m * N) = rlist N K m (fun q => f (o + q)) := by
  unfold rdRef; rw [h, hi]; simp only [Option.getD_some, List.toList_toArray]
  exact slice_rlist f hom

/-- The value a call wrote, at a ring boundary. -/
theorem hasR_wr {N K : ℕ} {s s' : Store} {b : String} {n o m : ℕ} {f g : ℕ → RR N K}
    (h : HasR N K s b n f) (h' : ∀ a, s.lookup b = some a → s'.lookup b = some (wr a (o * N) (rlist N K m g)))
    (hom : o + m ≤ n) : HasR N K s' b n (upd f o m g) := by
  unfold HasR; rw [h' _ h, wr_rlist f g hom]

/-- A whole buffer written. -/
theorem hasR_full {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {g : ℕ → RR N K} {a : Array ℕ}
    (ha : s.lookup b = some a) (hz : a.size = n * N)
    (h' : ∀ a, s.lookup b = some a → s'.lookup b = some (wr a 0 (rlist N K n g))) :
    HasR N K s' b n g := by
  unfold HasR; rw [h' a ha, wr_all _ _ (by simp [hz])]

/-- A buffer of zeros holds zero ring elements. -/
theorem hasR_zeros {N K : ℕ} {s : Store} {b : String} {n : ℕ}
    (h : s.lookup b = some (Array.replicate (n * N) 0)) : HasR N K s b n 0 := by
  unfold HasR
  rw [h, Array.replicate_eq_toArray_replicate, ← rlist_zero N K n]
  rfl

theorem hasR_of_eq {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) (e : s'.lookup b = s.lookup b) : HasR N K s' b n f := e.trans h

theorem hasR_frame {N K : ℕ} {s s' : Store} {b o : String} {n : ℕ} {f : ℕ → RR N K}
    (h' : ∀ c, c ≠ o → s'.lookup c = s.lookup c) (hb : b ≠ o) (h0 : HasR N K s b n f) :
    HasR N K s' b n f := (h' b hb).trans h0

theorem size_of_hasR {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) : ∃ a, s.lookup b = some a ∧ a.size = n * N :=
  ⟨_, h, by simp⟩

end SigabaNeo.Circuit.RingOps
