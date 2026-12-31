import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixColumnTrace

/-!
# The online circuit follows the trace on the strided tape

For every supported radix and digit count, the column that the online
algorithm reads for coefficient `i` is the result of the `sample_g` trace
on the words `j*1024+i`. The minimal prefix has `K = Nat.clog b q` digits
and is followed by `w-K` redundant digits. Failure is preserved.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped ENNReal

noncomputable section

variable {b w : ℕ}

/-- Relabel a column of the minimal prefix and its extras as `w` digits. -/
def digits {m w : ℕ} (e : m = w) (x : ZV m) : ZV w := fun j => x (Fin.cast e.symm j)

theorem digits_at {m w : ℕ} (e : m = w) (x : ZV m) (j : Fin w) :
    digits e x j = x (Fin.cast e.symm j) := rfl

/-- Digit `j` below `K` comes from the descent, at the same index. -/
theorem digits_low {n r w : ℕ} (e : n+1+r = w) (x : ZV (n+1)) (y : ZV r) (j : Fin w)
    (hj : j.val < n+1) : digits e (Fin.append x y) j = x ⟨j.val,hj⟩ := by
  rw [digits_at]
  exact Fin.append_left x y ⟨j.val,hj⟩

/-- Digit `K+t` is the extra digit drawn at step `t`. -/
theorem digits_high {n r w : ℕ} (e : n+1+r = w) (x : ZV (n+1)) (y : ZV r) (j : Fin w)
    (hj : n+1 ≤ j.val) :
    digits e (Fin.append x y) j = y ⟨j.val-(n+1),by have := j.isLt; omega⟩ := by
  rw [digits_at]
  have c : Fin.cast e.symm j = Fin.natAdd (n+1) ⟨j.val-(n+1),by have := j.isLt; omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd]
    omega
  rw [c,Fin.append_right]

variable (p : Profile 2013265921 b w (G b) 0)

include p in
/-- The minimal prefix has `digits_for(base)` digits. -/
theorem prefix_count : Nat.clog b 2013265921 - 1 + 1 = Nat.clog b 2013265921 :=
  Nat.sub_add_cancel (Nat.clog_pos p.base p.modulus)

private theorem run_cast {m c : ℕ} (e : m = w) (a : Plan (ZV m) m)
    (sc : Script (1/2^18) c a) (cur : Lanes.Cursor) :
    cur.run (p := (e ▸ a : Plan (ZV w) w))
      (show Script (1/2^18) c (e ▸ a : Plan (ZV w) w) by subst m; exact sc) =
      (cur.run sc).map (digits e) := by
  subst e
  change cur.run sc = (cur.run sc).map id
  rw [Option.map_id]
  rfl

/-- The circuit reads the column script on the words of coefficient `i`. -/
theorem read (v : ZMod 2013265921) (f : Tape) (i : Fin 1024) :
    Lanes.read (gadgetScript p v) (columnWords b w)
      (online b w f (Fintype.equivFin _ ((),i))) =
      ((cursor (words b w f i.val) (columnWords b w) 0).run
        (columnScript p.prefixRadix (w - Nat.clog b 2013265921) v)).map (digits p.count) := by
  rw [Lanes.read_eq,← Lanes.Cursor.init,← start]
  exact run_cast p.count _ (columnScript p.prefixRadix (w - Nat.clog b 2013265921) v) _

variable {p}

/-- Any trace on the strided words gives the column of the circuit. -/
theorem Column.read {v : ZMod 2013265921} {f : Tape} {i : Fin 1024}
    {z : Option (ZV (Nat.clog b 2013265921 - 1 + 1 + (w - Nat.clog b 2013265921)))}
    (tr : Column p.prefixRadix (words b w f i.val) (columnWords b w)
      (w - Nat.clog b 2013265921) v z) :
    Lanes.read (gadgetScript p v) (columnWords b w)
      (online b w f (Fintype.equivFin _ ((),i))) = z.map (digits p.count) := by
  rw [RadixTrace.read,tr.run]

variable (p)

/-- The trace exists, and it returns the column or the failure of the circuit. -/
theorem trace_read (v : ZMod 2013265921) (f : Tape) (i : Fin 1024) :
    ∃ z, Column p.prefixRadix (words b w f i.val) (columnWords b w)
        (w - Nat.clog b 2013265921) v z ∧
      Lanes.read (gadgetScript p v) (columnWords b w)
        (online b w f (Fintype.equivFin _ ((),i))) = z.map (digits p.count) := by
  obtain ⟨z,tr⟩ := column p.prefixRadix (words b w f i.val) (columnWords b w)
    (w - Nat.clog b 2013265921) v
  exact ⟨z,tr,tr.read⟩

/-- Every digit that the circuit returns passed the signed range test. -/
theorem read_range (v : ZMod 2013265921) (f : Tape) (i : Fin 1024) {x : ZV w}
    (ok : Lanes.read (gadgetScript p v) (columnWords b w)
      (online b w f (Fintype.equivFin _ ((),i))) = some x) (j : Fin w) :
    |x j| ≤ 64 * 2^gLog b := by
  obtain ⟨z,tr,e⟩ := trace_read p v f i
  rw [e] at ok
  cases z with
  | none => contradiction
  | some u =>
    cases ok
    exact tr.range rfl _

section Algorithm

variable {a : Public w} {t : Secret w} (h : Generated b a t)

/-- The digit array of the online algorithm on the tape `f`, from one
trace per coefficient. A failed column fails the whole array. -/
theorem digits_eq (v : Fin (flatRows Unit 1024) → ZMod 2013265921) (f : Tape)
    (z : Fin 1024 →
      Option (ZV (Nat.clog b 2013265921 - 1 + 1 + (w - Nat.clog b 2013265921))))
    (tr : ∀ i : Fin 1024, Column (widths h.base h.cover).prefixRadix (words b w f i.val)
      (columnWords b w) (w - Nat.clog b 2013265921) (v (Fintype.equivFin _ ((),i))) (z i)) :
    Run.digits h v (online b w f) =
      (collect fun c => (z ((Fintype.equivFin (Unit × Fin 1024)).symm c).2).map
        (digits (widths h.base h.cover).count)).map
        (blocks (digitOrder 1024 (Equiv.punitProd (Fin w)))) := by
  unfold Run.digits Run.array
  congr 2
  funext c
  have e := Column.read (p := widths h.base h.cover)
    (tr ((Fintype.equivFin (Unit × Fin 1024)).symm c).2)
  have hc : Fintype.equivFin (Unit × Fin 1024)
      ((),((Fintype.equivFin (Unit × Fin 1024)).symm c).2) = c :=
    Equiv.apply_symm_apply _ c
  rw [hc] at e
  exact e

/-- The same statement for the launch that receives an accepted proposal. -/
theorem onlineDigits_eq (u : Target) (x : Generated.Coordinates w) (f : Tape)
    (z : Fin 1024 →
      Option (ZV (Nat.clog b 2013265921 - 1 + 1 + (w - Nat.clog b 2013265921))))
    (tr : ∀ i : Fin 1024, Column (widths h.base h.cover).prefixRadix (words b w f i.val)
      (columnWords b w) (w - Nat.clog b 2013265921)
      ((coeffOrder (fun _ : Unit => u) - coeffOrder (fun _ : Unit => Transform.ap b a x))
        (Fintype.equivFin _ ((),i))) (z i)) :
    Run.onlineDigits h u x (online b w f) =
      (collect fun c => (z ((Fintype.equivFin (Unit × Fin 1024)).symm c).2).map
        (digits (widths h.base h.cover).count)).map
        (blocks (digitOrder 1024 (Equiv.punitProd (Fin w)))) :=
  digits_eq h _ f z tr

end Algorithm

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace
