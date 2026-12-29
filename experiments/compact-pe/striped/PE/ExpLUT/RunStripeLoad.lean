import PE.ExpLUT.RunStripeContracts

/-! # Loading the active words and advancing the queue in a grid tick -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace Load

variable {D : Dims} {κ i : ℕ} {p : Plan} {e : Env} {s : Bank D}

private def laneBody : Node := .seq [
  low (cell "Dg") (cell "L"),
  sub (cell "L") (cell "L") (cell "Dg"),
  half (cell "L") (cell "L"),
  sub (cell "Dg") (cell "Dg") (cell "H" "r" 1),
  .select (cell "L") (cell "H" "r" 1) (cell "Q" "c" "T") (cell "L")]

private def queueBody : Node :=
  .select (cell "Q") (cell "H" "r" 1) (cell "Q" "c" "T") (cell "Q")

private def liveAt (p : Plan) (e : Env) (s : Bank D) (j : ℕ) : ZMod D.q :=
  if marker e s = 0 then ↑((s "L" j).val / 2) else s "Q" (p.T+j)

private def digitAt (e : Env) (s : Bank D) (j : ℕ) : ZMod D.q :=
  ↑((s "L" j).val % 2) - marker e s

private def queueAt (p : Plan) (e : Env) (s : Bank D) (j : ℕ) : ZMod D.q :=
  if marker e s = 0 then s "Q" j else s "Q" (p.T+j)

private theorem indices (h : Params D p e) (hr : e "r" < span p) (hi : i < span p) :
    let f := FitsRef D κ p (bindVar e "c" i)
    f (cell "L") ∧ f (cell "Dg") ∧ f (cell "H" "r" 1) ∧
    f (cell "Q" "c" "T") ∧ f (cell "Q") := by
  have ht := T_le_span p
  have bound {b x : String} {a : Size} (hb : cap D p b = 3 * span p)
      (ha : a.eval κ (bindVar e "c" i) + bindVar e "c" i x < 3 * span p) :
      FitsRef D κ p (bindVar e "c" i) (cell b x a) := by
    refine ⟨?_, by decide⟩
    simpa [cell, Index.eval, Size.eval, hb] using Nat.succ_le_of_lt ha
  refine ⟨bound rfl ?_, bound rfl ?_, bound rfl ?_, bound rfl ?_, bound rfl ?_⟩ <;>
    simp [Size.eval, bindVar, h.t] <;> omega

private theorem readCell (b : String) :
    get s κ (bindVar e "c" i) (cell b) = s b i := by
  simp [get, cell, Index.eval, Size.eval, bindVar]

private theorem writeCell (b : String) (v : ZMod D.q) :
    set s κ (bindVar e "c" i) (cell b) v = put s b i v := by
  simp [set, cell, Index.eval, Size.eval, bindVar]

private theorem readMarker :
    get s κ (bindVar e "c" i) (cell "H" "r" 1) = marker e s := by
  simp [get, cell, Index.eval, Size.eval, bindVar, marker]

private theorem readAhead (h : Params D p e) :
    get s κ (bindVar e "c" i) (cell "Q" "c" "T") = s "Q" (p.T+i) := by
  simp [get, cell, Index.eval, Size.eval, bindVar, h.t]

private theorem untouched {j : ℕ} (hj : j ≠ i) (a b : String) (v : ZMod D.q) :
    put s a i v b j = s b j := by
  by_cases h : b = a <;> simp [put, h, hj]

private theorem quotient (x : ZMod D.q) :
    (2 : ZMod D.q)^(D.K-1) * (x - ↑(x.val % 2)) = ↑(x.val / 2) := by
  simpa only [ZMod.natCast_zmod_val] using half_even D x.val

/-- Execute one lane, keeping the low bit until after the exact halving. -/
private theorem laneStep (h : Params D p e) (hr : e "r" < span p) (hi : i < p.T)
    (s : Bank D) :
    ∃ t, Runs D κ p (bindVar e "c" i) laneBody s t ∧ Preserves s t ["L","Dg"] ∧
      (∀ b j, j ≠ i → t b j = s b j) ∧
      t "L" i = liveAt p e s i ∧ t "Dg" i = digitAt e s i := by
  obtain ⟨hl, hd, hm, hq, _⟩ := indices (κ := κ) h hr (hi.trans_le (T_le_span p))
  have hk := (h.bind "c" i (by decide)).k
  let bit : ZMod D.q := ↑((s "L" i).val % 2)
  let u := put s "Dg" i bit
  let v := put u "L" i (s "L" i - bit)
  let w := put v "L" i (↑((s "L" i).val / 2))
  let z := put w "Dg" i (digitAt e s i)
  refine ⟨put z "L" i (liveAt p e s i), ?_, ?_, ?_, ?_, ?_⟩
  · refine Runs.cons (t := u) ?_ (Runs.cons (t := v) ?_ (Runs.cons (t := w) ?_
      (Runs.cons (t := z) ?_ (Runs.cons ?_ Runs.nil))))
    · simpa [low, writeCell, readCell, Size.eval, slice, u, bit] using
        Runs.bit (s := s) (i := 0) hk hd hl
    · simpa [writeCell, readCell, v, u, put] using Runs.sub (s := u) hk hl hl hd
    · simpa [writeCell, readCell, w, v, put, bit, quotient (D := D)] using
        Runs.half (s := v) hk hl hl
    · simpa [writeCell, readCell, readMarker, z, digitAt, marker, w, v, u, bit, put] using
        Runs.sub (s := w) hk hd hd hm
    · have hz := Runs.sel (s := z) hl hm hq hl
      have m : marker e z = marker e s := by simp [marker, z, w, v, u, put]
      have q : z "Q" = s "Q" := by simp [z, w, v, u, put]
      have l : z "L" i = ↑((s "L" i).val / 2) := by simp [z, w, put]
      rw [writeCell, readMarker, readAhead h, readCell, m, q, l] at hz
      exact hz
  · intro b hb
    simp at hb
    simp [z, w, v, u, put, hb.1, hb.2]
  · intro b j hj
    simp only [z, w, v, u, untouched hj]
  · simp [put]
  · simp [z, put]

private theorem queueStep (h : Params D p e) (hr : e "r" < span p) (hi : i < span p)
    (s : Bank D) :
    Runs D κ p (bindVar e "c" i) queueBody s (put s "Q" i (queueAt p e s i)) := by
  obtain ⟨_, _, hm, hq, hc⟩ := indices (κ := κ) h hr hi
  simpa only [queueBody, writeCell, readCell, readMarker, readAhead h, queueAt] using
    Runs.sel (s := s) hc hm hq hc

/-- A loop cursor separates completed writes from untouched reads. -/
private structure Prefix {α : Type} (i : ℕ) (old target current : ℕ → α) : Prop where
  done : ∀ j < i, current j = target j
  pending : ∀ j, i ≤ j → current j = old j

variable {α : Type} {old target current next : ℕ → α}

private theorem startPrefix : Prefix 0 old target old :=
  ⟨by simp, fun _ _ => rfl⟩

private theorem extendPrefix (h : Prefix i old target current)
    (keep : ∀ j, j ≠ i → next j = current j) (write : next i = target i) :
    Prefix (i+1) old target next := by
  constructor
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (keep j lt.ne).trans (h.done j lt)
    · exact write
  · intro j hj
    have lt : i < j := hj
    exact (keep j lt.ne').trans (h.pending j lt.le)

private theorem lanes (h : Params D p e) (hr : e "r" < span p) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "T" laneBody) s t ∧ Preserves s t ["L","Dg"] ∧
      Prefix p.T (s "L") (liveAt p e s) (t "L") ∧
      Prefix p.T (s "Dg") (digitAt e s) (t "Dg") := by
  refine Runs.loop_inv (I := fun i v => Preserves s v ["L","Dg"] ∧
      Prefix i (s "L") (liveAt p e s) (v "L") ∧
      Prefix i (s "Dg") (digitAt e s) (v "Dg"))
    (n := p.T) h.t ⟨fun _ _ => rfl, startPrefix, startPrefix⟩ ?_
  rintro i hi v ⟨frame, live, digit⟩
  obtain ⟨w, run, other, keep, hl, hd⟩ := laneStep (κ := κ) h hr hi v
  have hm : marker e v = marker e s := by
    rw [marker, frame "H" (by decide), marker]
  have hq := frame "Q" (by decide)
  have hv := live.pending i le_rfl
  refine ⟨w, run, fun b hb => (other b hb).trans (frame b hb),
    extendPrefix live (keep "L") ?_, extendPrefix digit (keep "Dg") ?_⟩
  · rw [hl, liveAt, liveAt, hm, hv, hq]
  · rw [hd, digitAt, digitAt, hm, hv]

private theorem queue (h : Params D p e) (hr : e "r" < span p) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "F" queueBody) s t ∧ Preserves s t ["Q"] ∧
      Prefix (span p) (s "Q") (queueAt p e s) (t "Q") := by
  refine Runs.loop_inv (I := fun i v => Preserves s v ["Q"] ∧
      Prefix i (s "Q") (queueAt p e s) (v "Q"))
    (n := span p) h.f ⟨fun _ _ => rfl, startPrefix⟩ ?_
  rintro i hi v ⟨frame, q⟩
  refine ⟨_, queueStep h hr hi v, ?_, extendPrefix q (fun j hj => untouched hj _ _ _) ?_⟩
  · intro b hb
    rw [put, Function.update_of_ne (show b ≠ "Q" by simpa using hb), frame b hb]
  · have hm : marker e v = marker e s := by
      rw [marker, frame "H" (by decide), marker]
    -- Both possible sources still belong to the unprocessed suffix.
    simp only [put, Function.update_self, queueAt, hm,
      q.pending i le_rfl, q.pending (p.T+i) (Nat.le_add_left _ _)]

end Load

/-- Execute both loading loops of `Grid.tick`. The marker may be any word.
Only a zero marker keeps the queue stationary and selects the halved live word. -/
theorem load_grid : LoadSpec := by
  intro D κ p e s h hr
  obtain ⟨v, lanes, first, live, digit⟩ := Load.lanes (κ := κ) h hr s
  obtain ⟨t, queue, second, q⟩ := Load.queue (κ := κ) h hr v
  refine ⟨t, Runs.cons lanes (Runs.cons queue Runs.nil),
    { frame := ?_, live := ?_, digit := ?_, queue := ?_, tail := ?_ }⟩
  · intro b hb
    simp at hb
    rw [second b (by simp [hb]), first b (by simp [hb])]
  · rw [second "L" (by decide)]
    exact live.done
  · rw [second "Dg" (by decide)]
    exact digit.done
  · intro j hj
    rw [q.done j hj, Load.queueAt, marker, marker, first "H" (by decide), first "Q" (by decide)]
  · intro j hj
    rw [q.pending j hj, first "Q" (by decide)]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
