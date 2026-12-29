import PE.ExpLUT.RunStripePassSpec

/-! # Signed scatter for one inverse transform row -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace DepositProof

variable {D : Dims} {κ i : ℕ} {p : Plan} {e : Env} {s : Bank D}

private theorem ptrFits {b : String} (hc : cap D p b = 3 * span p) :
    FitsRef D κ p e (ptr b) := by
  have := span_pos p
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  rw [hc]
  omega

private theorem cellFits {b : String} (hc : cap D p b = 3 * span p) (hi : i < span p) :
    FitsRef D κ p (bindVar e "c" i) (cell b) := by
  refine ⟨?_, by decide⟩
  simp [cell, Index.eval, Size.eval, bindVar, hc]
  omega

private theorem readCell (b : String) :
    get s κ (bindVar e "c" i) (cell b) = s b i := by
  simp [get, cell, Index.eval, Size.eval, bindVar]

private theorem writeCell (b : String) (v : ZMod D.q) :
    set s κ (bindVar e "c" i) (cell b) v = put s b i v := by
  simp [set, cell, Index.eval, Size.eval, bindVar]

/-- The unprocessed suffix still contains the original coefficients.
In particular each addition can read its own destination before overwriting it. -/
private theorem scanBank {b : String} {body : Node} (h : Params D p e) (v : Mem D)
    (step : ∀ j < span p, ∀ t : Bank D, Preserves s t [b] → t b j = s b j →
      Runs D κ p (bindVar e "c" j) body t (put t b j (v j))) :
    ∃ t, Runs D κ p e (.loop "c" "F" body) s t ∧ Preserves s t [b] ∧
      ∀ j < span p, t b j = v j := by
  let I := fun k (t : Bank D) => Preserves s t [b] ∧
    ∀ j, t b j = if j < k then v j else s b j
  have init : I 0 s := ⟨fun _ _ => rfl, by simp⟩
  have next : ∀ j < span p, ∀ t, I j t → ∃ u,
      Runs D κ p (bindVar e "c" j) body t u ∧ I (j+1) u := by
    rintro j hj t ⟨frame, value⟩
    refine ⟨_, step j hj t frame (by simpa using value j), ?_, ?_⟩
    · intro a ha
      exact (Function.update_of_ne (show a ≠ b by simpa using ha) _ _).trans (frame a ha)
    · intro k
      by_cases he : k = j
      · subst k
        simp [put]
      · have lt : k < j + 1 ↔ k < j := by omega
        simp [put, he, lt, value k]
  obtain ⟨t, run, frame, value⟩ := Runs.loop_inv (n := span p) (sz := "F") h.f init next
  exact ⟨t, run, frame, fun j hj => (value j).trans (ite_eq_left hj)⟩

private def signedBody : Node := .seq [
  sub (cell "row") (cell "sum") (cell "part"),
  .select (cell "row") (cell "high") (ptr "O") (cell "row")]

/-- Only the low half uses the result of the subtraction. Neither source
needs a specified value past the end of its half. -/
private theorem signedRow (h : Params D p e) (fixed : Fixed p s) {x : Mem D}
    (lo : ∀ i < p.M, s "sum" i = x i) (hi : ∀ i < p.M, s "part" i = x (p.M+i)) :
    ∃ t, Runs D κ p e (.loop "c" "F" signedBody) s t ∧ Preserves s t ["row"] ∧
      ∀ i < span p, t "row" i = if i < p.M then diff p x i else 0 := by
  apply scanBank h (fun i => if i < p.M then diff p x i else 0)
  intro j hj t frame _
  have row : FitsRef D κ p (bindVar e "c" j) (cell "row") := cellFits rfl hj
  have subRun := Runs.sub (s := t) (h.bind "c" j (by decide)).k row
    (cellFits (b := "sum") rfl hj) (cellFits (b := "part") rfl hj)
  rw [writeCell, readCell, readCell] at subRun
  let u := put t "row" j (t "sum" j - t "part" j)
  have selRun := Runs.sel (s := u) row (cellFits (b := "high") rfl hj)
    (ptrFits (b := "O") rfl) row
  have mask : u "high" j = if j < p.M then 0 else 1 := by
    simp [u, put, frame "high" (by decide), fixed.high j hj]
  have zero : get u κ (bindVar e "c" j) (ptr "O") = 0 := by
    change u "O" 0 = 0
    simp [u, put, frame "O" (by decide), fixed.zero]
  rw [writeCell, readCell, readCell, mask, zero] at selRun
  refine Runs.cons subRun (.cons ?_ .nil)
  by_cases hlow : j < p.M
  · simpa [hlow, u, put, frame "sum" (by decide), frame "part" (by decide),
      lo j hlow, hi j hlow, diff] using selRun
  · simpa [hlow, unit_ne_zero D, u, put] using selRun

private theorem accumulate (h : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "F" (add (cell "spread") (cell "spread") (cell "part")))
      s t ∧ Preserves s t ["spread"] ∧
      ∀ i < span p, t "spread" i = s "spread" i + s "part" i := by
  apply scanBank h (fun i => s "spread" i + s "part" i)
  intro j hj t frame old
  have dest : FitsRef D κ p (bindVar e "c" j) (cell "spread") := cellFits rfl hj
  have run := Runs.add (s := t) (h.bind "c" j (by decide)).k dest dest
    (cellFits (b := "part") rfl hj)
  rw [writeCell, readCell, readCell, old, frame "part" (by decide)] at run
  exact run

private theorem offset {n : ℕ} {a : ZMod D.q} (h : Params D p e)
    (ha : a = ↑n) (hn : n < span p) : a.val = n := by
  rw [ha, ZMod.val_natCast_of_lt (hn.trans h.width)]

end DepositProof
open DepositProof

/-- Subtract the upper half, shift the padded difference by the current
target, add it to the running spread and advance one block. -/
theorem save_grid : SaveSpec := by
  intro D κ p e s x h fixed hk target hs
  have period : p.P = 2 * p.M := rfl
  have hp := period_lt_span p
  have mid := offset h fixed.mid (by omega)
  obtain ⟨u, splitRun, fu, part⟩ := slide_grid (κ := κ) false "part" "sum" "mid" h fixed.zero
    (by rw [mid]; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  have disjoint : ∀ b ∈ constants, b ∉ ["part","tmp","test"] := by decide
  have fixedU := fixed.keep (t := u) (fun b hb => fu b (disjoint b hb))
  have lo : ∀ j < p.M, u "sum" j = x j := by
    intro j hj
    rw [fu "sum" (by decide), hs j (by omega)]
  have hi : ∀ j < p.M, u "part" j = x (p.M+j) := by
    intro j hj
    rw [part j (by omega), mid]
    simp only [slideAt, Bool.false_eq_true, ite_false, zext,
      ite_eq_left (show p.M+j < span p by omega), hs _ (by omega : p.M+j < p.P)]
  obtain ⟨v, rowRun, fv, row⟩ := signedRow (κ := κ) h fixedU lo hi
  have vz : v "O" 0 = 0 := by rw [fv "O" (by decide), fixedU.zero]
  have vt : v "target" 0 = ↑(e "k" * p.m) := by
    rw [fv "target" (by decide), fu "target" (by decide), target]
  have pos := offset h vt (shift_fit p hk)
  obtain ⟨w, moveRun, fw, moved⟩ := slide_grid (κ := κ) true "part" "row" "target" h vz
    (by rw [pos]; exact shift_fit p hk) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a, addRun, fa, sum⟩ := accumulate (κ := κ) h w
  have addr : FitsRef D κ p e (ptr "target") := ptrFits rfl
  have advance := Runs.add (s := a) h.k addr addr (ptrFits (b := "block") rfl)
  change Runs _ _ _ _ _ a (put a "target" 0 (a "target" 0 + a "block" 0)) at advance
  refine ⟨_, Runs.cons splitRun (.cons rowRun (.cons moveRun (.cons addRun (.cons advance .nil)))),
    ?_, ?_, ?_⟩
  · intro b hb
    simp at hb
    simp [put, hb, fa b (by simp [hb]), fw b (by simp [hb]), fv b (by simp [hb]),
      fu b (by simp [hb])]
  · simp only [put, Function.update_self, fa "target" (by decide), fw "target" (by decide),
      vt, fa "block" (by decide), fw "block" (by decide), fv "block" (by decide),
      fixedU.block, Nat.succ_mul, Nat.cast_add]
  · intro j hj
    have sublt : j - e "k" * p.m < span p := (Nat.sub_le _ _).trans_lt hj
    rw [put, Function.update_of_ne (by decide : "spread" ≠ "target"), sum j hj,
      fw "spread" (by decide), fv "spread" (by decide), fu "spread" (by decide),
      moved j hj, pos]
    simp only [slideAt, ite_true, zext, ite_eq_left sublt, row _ sublt, ite_and]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
