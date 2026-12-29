import PE.ExpLUT.RunStripeLowerSpec

/-!
# Copying a scratch interval

The source slice comes from the original bank, including when the source
and destination intervals overlap in the same buffer.
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo.Circuit Dim

namespace CopyLower

variable {D : Dims} {p : Plan} {s : Bank D} {b x : String} {i k n : ℕ}

private theorem byte_at {j : ℕ} {hj : j < (bytes p s b).toList.length} :
    (bytes p s b).toList[j] = (s b j).val := by
  simp [bytes]

private theorem slice_bound (y : ℕ) (hy : y ∈ ((bytes p s x).toList.drop k).take n) :
    y < 2 ^ D.K := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [List.getElem_take, List.getElem_drop, byte_at]
  exact word_bound _

private theorem copy_bytes (hb : i + n ≤ cap D p b) (hx : k + n ≤ cap D p x) :
    wr (bytes p s b) i (((bytes p s x).toList.drop k).take n) =
      bytes p (writeRange s b i n (fun j => s x (k + j))) b := by
  have hp : ((bytes p s b).toList.take i).length = i := by simp; omega
  have hn : (((bytes p s x).toList.drop k).take n).length = n := by simp; omega
  apply Array.ext'
  rw [wr, List.toList_toArray, hn]
  apply List.ext_getElem
  · simp only [List.length_append, hp, hn, List.length_drop, Array.length_toList, bytes_size]
    omega
  intro j _ _
  rw [byte_at, writeRange, Function.update_self]
  -- Split at the two append boundaries in the order used by `wr`.
  by_cases beforeEnd : j < i + n
  · rw [List.getElem_append_left (by rw [List.length_append, hp, hn]; exact beforeEnd)]
    by_cases beforeStart : j < i
    · rw [List.getElem_append_left (by omega), List.getElem_take, byte_at,
        ite_eq_right (by omega)]
    · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
        byte_at, ite_eq_left (by omega), hp]
  · rw [List.getElem_append_right (by rw [List.length_append, hp, hn]; omega),
      List.getElem_drop, byte_at, ite_eq_right (by omega), List.length_append, hp, hn,
      Nat.add_sub_of_le (by omega)]

end CopyLower

/-- A circuit copy realizes a bank range write and preserves the non-scratch store. -/
theorem copy_bank : CopySpec := by
  intro D κ S p e s z x sz n m _ _ _ _ H hbuf hk hsz hz hx a ha
  subst n
  have run := run_copy (explutCircuit S) κ H (d := z) (src := x) (c := sz) (env := e)
    (ha.atRef hx) (by rw [bytes_size]; exact hx.1)
    (ha.atRef hz) (hbuf z.buf hz.name) (by rw [bytes_size]; exact hz.1)
    (fun y hy => by simpa only [Size.eval, hk] using CopyLower.slice_bound y hy)
  rw [CopyLower.copy_bytes hz.1 hx.1] at run
  refine ⟨_, run, ?_, ?_⟩
  · intro b hb
    by_cases he : b = z.buf
    · subst b
      exact lookup_put_self' _ _ _ (by rw [ha.atRef hz]; rfl)
    · rw [lookup_put_ne' _ _ _ _ he, ha b hb]
      simp only [bytes, writeRange, Function.update_of_ne he]
  · intro b hb
    exact lookup_put_ne' _ _ _ _ (fun he => hb (he.symm ▸ hz.name))

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
