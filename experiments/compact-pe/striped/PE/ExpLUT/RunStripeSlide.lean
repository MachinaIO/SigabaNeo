import PE.ExpLUT.RunStripeContracts

/-!
# Execution of the padded barrel shift

The initial copy snapshots the source, which may alias scratch space.
Each stage reads the current destination only through the active window.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace SlideProof

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}
  {dst src a : String} {base sz : Size} {i n : ℕ}

private theorem local_cap (D : Dims) (p : Plan) {x : String} (hx : x ∈ localNames) :
    cap D p x = 3 * span p := by
  have ne : ∀ y, y ∉ localNames → x ≠ y := fun _ hy eq => hy (eq ▸ hx)
  simp [cap, hx, ne "PX" (by decide), ne "PY" (by decide), ne "PZ" (by decide),
    ne "table" (by decide)]

private theorem fit_ptr (hx : src ∈ localNames) (he : base.eval κ e = i)
    (hi : i + n ≤ 3 * span p) (hn : 0 < n) : FitsRef D κ p e (ptr src base) n := by
  change base.eval κ e + n ≤ cap D p src ∧ 0 < n
  rw [he, local_cap D p hx]
  exact ⟨hi, hn⟩

private theorem fit_scalar (hx : src ∈ localNames) : FitsRef D κ p e (ptr src) :=
  fit_ptr (i := 0) hx rfl (by have := span_pos p; omega) (by decide)

private theorem cell_eval {j : ℕ} (x : String)
    (he : base.eval κ (bindVar e "c" j) = i) :
    (cell x "c" base).idx.eval κ (bindVar e "c" j) = i + j := by
  change base.eval κ (bindVar e "c" j) + (1 * bindVar e "c" j "c" + 0) = _
  rw [he]
  simp [bindVar]

private theorem cell_zero (κ : ℕ) (e : Env) (j : ℕ) (x : String) :
    (cell x).idx.eval κ (bindVar e "c" j) = j :=
  (cell_eval (base := 0) (i := 0) x rfl).trans (Nat.zero_add j)

private theorem fit_cell {j : ℕ} (hx : dst ∈ localNames) (hj : j < 3 * span p) :
    FitsRef D κ p (bindVar e "c" j) (cell dst) := by
  unfold FitsRef
  rw [cell_zero]
  change j + 1 ≤ cap D p dst ∧ 0 < 1
  rw [local_cap D p hx]
  exact ⟨hj, by decide⟩

/-- One forward pass writing a single bank. The cell about to be written
still holds its original value, even when the instruction also reads it. -/
private theorem sweep {body : Node} (v : Mem D) (hn : sz.eval κ e = n)
    (step : ∀ j < n, ∀ t : Bank D, Preserves s t [dst] → t dst j = s dst j →
      Runs D κ p (bindVar e "c" j) body t (put t dst j (v j))) :
    ∃ t, Runs D κ p e (.loop "c" sz body) s t ∧ Preserves s t [dst] ∧
      ∀ j < n, t dst j = v j := by
  let I := fun k (t : Bank D) => Preserves s t [dst] ∧
    (∀ j < k, t dst j = v j) ∧ (∀ j, k ≤ j → t dst j = s dst j)
  have init : I 0 s := ⟨fun _ _ => rfl, by simp, fun _ _ => rfl⟩
  suffices h : ∃ t, Runs D κ p e (.loop "c" sz body) s t ∧ I n t by
    obtain ⟨t, hr, hf, hv, _⟩ := h
    exact ⟨t, hr, hf, hv⟩
  apply Runs.loop_inv hn init
  intro j hj t ht
  obtain ⟨hf, hv, hu⟩ := ht
  refine ⟨_, step j hj t hf (hu j le_rfl), ?_, ?_, ?_⟩
  · intro x hx
    have hne : x ≠ dst := by simpa using hx
    exact (Function.update_of_ne hne _ _).trans (hf x hx)
  · intro k hk
    unfold put
    rw [Function.update_self]
    by_cases he : k = j
    · subst k; exact Function.update_self _ _ _
    · rw [Function.update_of_ne he, hv k (by omega)]
  · intro k hk
    unfold put
    rw [Function.update_self, Function.update_of_ne (by omega : k ≠ j), hu k (by omega)]

private theorem clear (h : Params D p e) (hz : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" (.mul 2 "F") (.copy (cell "tmp") (ptr "O") 1)) s t ∧
      Preserves s t ["tmp"] ∧ ∀ j < 2 * span p, t "tmp" j = 0 := by
  apply sweep (fun _ => 0) (congrArg (2 * ·) h.f)
  intro j hj t hf _
  have ho : t "O" 0 = 0 := by rw [hf "O" (by decide), hz]
  have hr := Runs.copy_one (s := t) (κ := κ) (e := bindVar e "c" j)
    (fit_cell (p := p) (dst := "tmp") (by decide) (by omega))
    (fit_scalar (src := "O") (by decide))
  unfold set get at hr
  rw [cell_zero] at hr
  change Runs _ _ _ _ _ t (put t "tmp" j (t "O" 0)) at hr
  rw [ho] at hr
  exact hr

/-- A bulk copy, including the cells left alone on either side. -/
private theorem copy_window (h : Params D p e) (hd : dst ∈ localNames)
    (hs : src ∈ localNames) (he : base.eval κ e = i) (hi : i ≤ span p) (s : Bank D) :
    ∃ t, Runs D κ p e (.copy (ptr dst base) (ptr src) "F") s t ∧
      Preserves s t [dst] ∧ ∀ j, t dst j =
        if i ≤ j ∧ j < i + span p then s src (j-i) else s dst j := by
  have hp := span_pos p
  refine ⟨_, Runs.copy (show Size.eval κ e "F" = span p from h.f)
    (fit_ptr hd he (by omega) hp) (fit_ptr (i := 0) hs rfl (by omega) hp), ?_, ?_⟩
  · intro x hx
    exact Function.update_of_ne (by simpa using hx : x ≠ dst) _ _
  · intro j
    unfold writeRange
    change Function.update s dst _ dst j = _
    rw [Function.update_self]
    change (if base.eval κ e ≤ j ∧ j < base.eval κ e + span p then
      s src (0 + (j - base.eval κ e)) else s dst j) = _
    rw [he, Nat.zero_add]

private theorem select_window (h : Params D p e) (hd : dst ∈ localNames)
    (ht : dst ≠ "tmp") (hb : dst ≠ "test")
    (he : ∀ j, base.eval κ (bindVar e "c" j) = i) (hi : i ≤ span p) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "F" (.select (cell dst) (ptr "test")
      (cell "tmp" "c" base) (cell dst))) s t ∧ Preserves s t [dst] ∧
      ∀ j < span p, t dst j = if s "test" 0 = 0 then s dst j else s "tmp" (i+j) := by
  apply sweep (fun j => if s "test" 0 = 0 then s dst j else s "tmp" (i+j))
    (show Size.eval κ e "F" = span p from h.f)
  intro j hj t hf hu
  have hz : FitsRef D κ p (bindVar e "c" j) (cell dst) := fit_cell hd (by omega)
  have hx : FitsRef D κ p (bindVar e "c" j) (cell "tmp" "c" base) := by
    unfold FitsRef
    rw [cell_eval _ (he j)]
    change i + j + 1 ≤ cap D p "tmp" ∧ 0 < 1
    rw [local_cap D p (by decide : "tmp" ∈ localNames)]
    omega
  have hr := Runs.sel (s := t) hz (fit_scalar (src := "test") (by decide)) hx hz
  unfold set get at hr
  rw [cell_zero, cell_eval _ (he j)] at hr
  change Runs _ _ _ _ _ t (put t dst j
    (if t "test" 0 = 0 then t dst j else t "tmp" (i+j))) at hr
  rw [hf "test" (by simp [Ne.symm hb]), hf "tmp" (by simp [Ne.symm ht]), hu] at hr
  exact hr

private theorem test_bit (h : Params D p e) (ha : a ∈ localNames) (κ : ℕ) (s : Bank D) :
    ∃ t, Runs D κ p e (.call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"moveBit"] [ptr a] [ptr "test"]) s t ∧
      Preserves s t ["test"] ∧ (t "test" 0 = 0 ↔ slice 1 (e "moveBit") (s a 0).val = 0) := by
  refine ⟨_, Runs.bit h.k (fit_scalar (src := "test") (by decide)) (fit_scalar ha), ?_, ?_⟩
  · intro x hx
    exact Function.update_of_ne (by simpa using hx : x ≠ "test") _ _
  · unfold set put
    change Function.update s "test" (Function.update (s "test") 0
      (↑(slice 1 (e "moveBit") (s a 0).val))) "test" 0 = 0 ↔ _
    rw [Function.update_self, Function.update_self]
    have hq : slice 1 (e "moveBit") (s a 0).val < D.q := by
      have ht : slice 1 (e "moveBit") (s a 0).val < 2 := slice_lt 1 _ _
      have := span_pos p
      have := h.width
      omega
    constructor
    · intro he
      rw [← ZMod.val_natCast_of_lt hq, he, ZMod.val_zero]
    · intro he
      rw [he, Nat.cast_zero]

private def writeBase (b : Bool) : Size := if b then Size.pow2 "moveBit" else 0
private def readBase (b : Bool) : Size := if b then 0 else Size.pow2 "moveBit"

/-- In a left shift, reads above the active window must return zero.
For a right shift, only the leading padding is needed. -/
private theorem padded_read (b : Bool) (r : ℕ) (hr : r ≤ span p)
    (w t : Mem D) (v : Mem D) (z : Mem D)
    (hz : ∀ j < 2 * span p, z j = 0)
    (hw : ∀ j < span p, w j = v j)
    (ht : ∀ j, t j =
      if (if b then r else 0) ≤ j ∧ j < (if b then r else 0) + span p
      then w (j - (if b then r else 0)) else z j)
    (hv : b = false → ∀ j, span p ≤ j → v j = 0) :
    ∀ j < span p, t ((if b then 0 else r) + j) = slideAt b r v j := by
  intro j hj
  rw [ht]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_le, true_and, Nat.zero_add,
      Nat.sub_zero, slideAt]
    split
    · exact hw _ (by omega)
    · rw [hz _ (by omega), hv rfl _ (by omega)]
  · simp only [ite_true, Nat.zero_add, slideAt]
    simp only [show j < r + span p by omega, and_true]
    split
    · exact hw _ (by omega)
    · exact hz _ (by omega)

private theorem barrel_tail (p : Plan) (offset d : ℕ) (v : Mem D) :
    ∀ j, span p ≤ j → barrel false offset (zext (D := D) p v) d j = 0 := by
  intro j hj
  rw [barrel_read]
  simp only [slideAt, Bool.false_eq_true, ite_false, zext]
  exact ite_eq_right (by omega)

private def stage (b : Bool) (dst a : String) : Node := .seq [
  .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,"moveBit"] [ptr a] [ptr "test"],
  .loop "c" (.mul 2 "F") (.copy (cell "tmp") (ptr "O") 1),
  .copy (ptr "tmp" (writeBase b)) (ptr dst) "F",
  .loop "c" "F" (.select (cell dst) (ptr "test") (cell "tmp" "c" (readBase b)) (cell dst))]

/-- Execute one bit of the shift. The hypothesis on the tail belongs to
the mathematical vector, with no assumption on physical cells past F. -/
private theorem stage_run (κ : ℕ) (b : Bool) (h : Params D p e) (hz : s "O" 0 = 0)
    (hd : dst ∈ localNames) (ha : a ∈ localNames)
    (ht : dst ≠ "tmp") (hb : dst ≠ "test") (hr : 2^(e "moveBit") ≤ span p)
    (v : Mem D) (hw : ∀ j < span p, s dst j = v j)
    (hv : b = false → ∀ j, span p ≤ j → v j = 0) :
    ∃ t, Runs D κ p e (stage b dst a) s t ∧ Preserves s t [dst,"tmp","test"] ∧
      ∀ j < span p, t dst j = if slice 1 (e "moveBit") (s a 0).val = 0 then v j
        else slideAt b (2^(e "moveBit")) v j := by
  let r := 2^(e "moveBit")
  have hwBase : (writeBase b).eval κ e = if b then r else 0 := by cases b <;> rfl
  have hrBase : ∀ j, (readBase b).eval κ (bindVar e "c" j) = if b then 0 else r := by
    intro j
    cases b <;> rfl
  obtain ⟨u, ru, fu, hu⟩ := test_bit h ha κ s
  have hu0 : u "O" 0 = 0 := by rw [fu "O" (by decide), hz]
  obtain ⟨z, rz, fz, hz0⟩ := clear (κ := κ) h hu0
  obtain ⟨w, rw', fw, hw'⟩ := copy_window h (by decide : "tmp" ∈ localNames) hd
    hwBase (by split <;> simp [r, hr]) z
  obtain ⟨t, rt, ft, hread⟩ := select_window h hd ht hb hrBase (by split <;> simp [r, hr]) w
  have keep (x : String) (hx : x ≠ "tmp") (hy : x ≠ "test") : w x = s x := by
    rw [fw x (by simp [hx]), fz x (by simp [hx]), fu x (by simp [hy])]
  refine ⟨t, Runs.cons ru (.cons rz (.cons rw' (.cons rt .nil))), ?_, ?_⟩
  · intro x hx
    simp at hx
    rw [ft x (by simp [hx.1]), keep x hx.2.1 hx.2.2]
  · have hzd : z dst = s dst := by rw [fz dst (by simp [ht]), fu dst (by simp [hb])]
    have htst : w "test" = u "test" := by
      rw [fw "test" (by decide), fz "test" (by decide)]
    have hpadded := padded_read (p := p) b r hr (z dst) (w "tmp") v (z "tmp")
      hz0 (by rw [hzd]; exact hw) hw' hv
    intro j hj
    rw [hread j hj, htst, keep dst ht hb, hw j hj, hpadded j hj]
    simp only [hu, r]

end SlideProof
open SlideProof

/-- Both directions of the variable shift, with a zero-extended source. -/
theorem slide_grid : SlideSpec := by
  intro D κ p e s b dst src a h hz hoff hd hs ha hdst hamt
  simp at hdst hamt
  obtain ⟨hdo, hdt, hdb, hda⟩ := hdst
  obtain ⟨hat, hab⟩ := hamt
  let offset := (s a 0).val
  let v := zext (D := D) p (s src)
  let I := fun d (t : Bank D) => Preserves s t [dst,"tmp","test"] ∧
    ∀ j < span p, t dst j = barrel b offset v d j
  obtain ⟨u, ru, fu, hu⟩ := copy_window h hd hs
    (show Size.eval κ e 0 = 0 from rfl) (Nat.zero_le _) s
  have init : I 0 u := by
    constructor
    · intro x hx
      exact fu x (by simp at hx; simp [hx.1])
    · intro j hj
      simp [hu j, barrel, v, zext, hj]
  have step : ∀ d < e "lgF", ∀ t, I d t → ∃ w,
      Runs D κ p (bindVar e "moveBit" d) (stage b dst a) t w ∧ I (d+1) w := by
    intro d hd' t ht
    obtain ⟨ft, ht⟩ := ht
    have ht0 : t "O" 0 = 0 := by rw [ft "O" (by simp [Ne.symm hdo]), hz]
    have hta : t a = s a := ft a (by simp [Ne.symm hda, hat, hab])
    have hr : 2^d ≤ span p := by
      rw [← h.lg]
      exact Nat.pow_le_pow_right (by decide) hd'.le
    have tail : b = false → ∀ j, span p ≤ j → barrel b offset v d j = 0 := by
      intro he
      subst b
      exact barrel_tail p offset d (s src)
    obtain ⟨w, run, fw, hw⟩ := stage_run κ b (h.bind "moveBit" d (by decide)) ht0 hd ha hdt hdb
      hr (barrel b offset v d) ht tail
    refine ⟨w, run, fun x hx => (fw x hx).trans (ft x hx), ?_⟩
    intro j hj
    rw [hw j hj, hta, barrel]
    change (if slice 1 d offset = 0 then _ else _) = _
    split <;> rfl
  obtain ⟨t, rt, ft, ht⟩ := Runs.loop_inv (show Size.eval κ e "lgF" = e "lgF" from rfl)
    init step
  refine ⟨t, Runs.cons ru (.cons rt .nil), ft, ?_⟩
  have hbound : offset < 2^(e "lgF") := by rw [h.lg]; exact hoff
  intro j hj
  rw [ht j hj, barrel_end b hbound]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
