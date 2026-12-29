import PE.ExpLUT.RunStripeContracts

/-! # Execution of the interleaved grid initializer -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace StartProof

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}

private theorem localCap {b : String} (hb : b ∈ localNames) :
    cap D p b = 3 * span p := by
  have h : b ∉ ["PX","PY","PZ","table"] := by
    intro hin
    simp at hin
    rcases hin with rfl|rfl|rfl|rfl <;> revert hb <;> decide
  simp at h
  simp [cap, h.1, h.2.1, h.2.2.1, h.2.2.2, hb]

private theorem scalarFits {b : String} (hb : b ∈ localNames) :
    FitsRef D κ p e (ptr b) := by
  have h := span_pos p
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  rw [localCap hb]
  omega

private theorem doubleLoop (hp : Params D p e) (hs : s "B" 0 = 1) :
    ∃ t, Runs D κ p e (.loop "b0" "T" (add (ptr "B") (ptr "B") (ptr "B"))) s t ∧
      Preserves s t ["B"] ∧ t "B" 0 = 2 ^ p.T := by
  refine Runs.loop_inv (I := fun j v => Preserves s v ["B"] ∧ v "B" 0 = 2 ^ j)
    (n := p.T) hp.t ⟨fun _ _ => rfl, by simpa using hs⟩ ?_
  rintro j _ v ⟨frame, val⟩
  have hf : FitsRef D κ p (bindVar e "b0" j) (ptr "B") := scalarFits (by decide)
  refine ⟨_, Runs.add (hp.bind "b0" j (by decide)).k hf hf hf, ?_, ?_⟩
  · intro b hb
    simp at hb
    change put v "B" 0 _ b = s b
    simp [put, hb, frame b (by simpa using hb)]
  · change put v "B" 0 (v "B" 0 + v "B" 0) "B" 0 = _
    simp [put, val, pow_succ, mul_two]

private theorem halfBias (D : Dims) (p : Plan) :
    (2 : ZMod D.q) ^ (D.K - 1) * 2 ^ p.T = (bias p.T : ZMod D.q) := by
  have h : (2 : ZMod D.q) ^ p.T = 2 * 2 ^ (p.T - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel p.T_pos]
  rw [h, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel D.K_pos, altTwo_pow_K, one_mul]
  simp [bias]

private def scalars : List Node := [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .copy (ptr "B") (ptr "U") 1,
  .loop "b0" "T" (add (ptr "B") (ptr "B") (ptr "B")),
  half (ptr "B") (ptr "B")]

private theorem stageScalars (hp : Params D p e) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e (.seq scalars) s t ∧
      Preserves s t ["O","B"] ∧ t "O" 0 = 0 ∧ t "B" 0 = (bias p.T : ZMod D.q) := by
  have u : FitsRef D κ p e (ptr "U") := scalarFits (by decide)
  have o : FitsRef D κ p e (ptr "O") := scalarFits (by decide)
  have b : FitsRef D κ p e (ptr "B") := scalarFits (by decide)
  let v := put s "O" 0 0
  let w := put v "B" 0 1
  have r₁ : Runs D κ p e (sub (ptr "O") (ptr "U") (ptr "U")) s v := by
    have r := Runs.sub (s := s) hp.k o u u
    rw [sub_self] at r
    exact r
  have r₂ : Runs D κ p e (.copy (ptr "B") (ptr "U") 1) v w := by
    have h : get v κ e (ptr "U") = 1 := by
      change v "U" 0 = 1
      simp [v, put, hu]
    have r := Runs.copy_one (s := v) b u
    rw [h] at r
    exact r
  obtain ⟨a, r₃, fr, ha⟩ := doubleLoop (κ := κ) (s := w) hp (by simp [w, put])
  have r₄ := Runs.half (s := a) hp.k b b
  change Runs D κ p e _ a (put a "B" 0 ((2 : ZMod D.q) ^ (D.K - 1) * a "B" 0)) at r₄
  rw [ha, halfBias] at r₄
  refine ⟨_, Runs.cons r₁ (.cons r₂ (.cons r₃ (.cons r₄ .nil))), ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
    simp [put, hx.1, hx.2, fr x (by simp [hx.2]), w, v]
  · simp [put, fr "O" (by decide), w, v]
  · simp [put]

/-- A local cell with its evaluated address and the required capacity check. -/
private structure Loc (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (r : Ref) (j : ℕ) : Prop where
  idx : r.idx.eval κ e = j
  fits : FitsRef D κ p e r

private theorem atPtr {b : String} (hb : b ∈ localNames) :
    Loc D κ p e (ptr b) 0 := ⟨rfl, scalarFits hb⟩

private theorem atCell {b : String} {base : Size} {j i : ℕ}
    (hb : b ∈ localNames) (h : base.eval κ (bindVar e "c" j) + j = i) (hi : i < 3 * span p) :
    Loc D κ p (bindVar e "c" j) (cell b "c" base) i := by
  have hx : (cell b "c" base).idx.eval κ (bindVar e "c" j) = i := by
    simpa [cell, Index.eval, bindVar, Size.eval] using h
  exact ⟨hx, by rw [FitsRef, hx, show (cell b "c" base).buf = b from rfl,
    localCap hb]; omega⟩

private theorem move {z x : Ref} {i j : ℕ} {a : ZMod D.q}
    (hz : Loc D κ p e z i) (hx : Loc D κ p e x j) (ha : s x.buf j = a) :
    Runs D κ p e (.copy z x 1) s (put s z.buf i a) := by
  have r := Runs.copy_one (s := s) hz.fits hx.fits
  unfold set get at r
  rw [hz.idx, hx.idx, ha] at r
  exact r

private def clearBody : Node := .seq [
  .copy (cell "H") (ptr "O") 1,
  .copy (cell "R") (ptr "O") 1,
  .copy (cell "Q" "c" "F") (ptr "O") 1]

private structure Cleared (p : Plan) (s : Bank D) (n : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v ["H","R","Q"]
  lowH : ∀ i < n, v "H" i = 0
  lowR : ∀ i < n, v "R" i = 0
  highQ : ∀ i < n, v "Q" (span p + i) = 0

private theorem clearStep (hp : Params D p e) (ho : s "O" 0 = 0)
    (j : ℕ) (hj : j < p.T) (v : Bank D) (hv : Cleared p s j v) :
    ∃ w, Runs D κ p (bindVar e "c" j) clearBody v w ∧ Cleared p s (j+1) w := by
  have ht := T_le_span p
  have hO : Loc D κ p (bindVar e "c" j) (ptr "O") 0 := atPtr (by decide)
  have hH : Loc D κ p (bindVar e "c" j) (cell "H") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have hR : Loc D κ p (bindVar e "c" j) (cell "R") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have hQ : Loc D κ p (bindVar e "c" j) (cell "Q" "c" "F") (span p + j) :=
    atCell (by decide) (congrArg (· + j) hp.f) (by omega)
  have vo : v "O" 0 = 0 := by rw [hv.frame "O" (by decide), ho]
  refine ⟨_, Runs.cons (move hH hO vo) (.cons (move hR hO (a := 0) ?_)
    (.cons (move hQ hO (a := 0) ?_) .nil)), ?_⟩
  · simp [ptr, cell, put, vo]
  · simp [ptr, cell, put, vo]
  constructor
  · intro b hb
    have fr := hv.frame b hb
    simp at hb
    simp [cell, put, hb.1, hb.2.1, hb.2.2, fr]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.lowH i h]
    · simp [cell, put]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.lowR i h]
    · simp [cell, put]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.highQ i h]
    · simp [cell, put]

private theorem clearLoop (hp : Params D p e) (ho : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" "T" clearBody) s t ∧ Cleared p s p.T t := by
  refine Runs.loop_inv (I := Cleared p s) (n := p.T) hp.t ?_ (clearStep hp ho)
  exact ⟨fun _ _ => rfl, by simp, by simp, by simp⟩

private def fillBody : Node := .seq [
  .copy (cell "H" "c" "T") (cell "H") 1,
  add (cell "Q") (cell "X") (ptr "B"),
  .copy (cell "R" "c" "T") (cell "Y") 1,
  .copy (cell "R" "c" (.add "T" "F")) (ptr "O") 1,
  .copy (cell "V") (cell "Y") 1,
  .copy (cell "V" "c" "F") (ptr "O") 1]

private theorem addBias {j : ℕ} {x b : ZMod D.q} (hp : Params D p e)
    (hq : Loc D κ p e (cell "Q") j) (hx : Loc D κ p e (cell "X") j)
    (vx : s "X" j = x) (vb : s "B" 0 = b) :
    Runs D κ p e (add (cell "Q") (cell "X") (ptr "B")) s (put s "Q" j (x + b)) := by
  have r := Runs.add (s := s) hp.k hq.fits hx.fits
    (scalarFits (b := "B") (by decide))
  unfold set get at r
  rw [hq.idx, hx.idx] at r
  subst x b
  exact r

/-- Reads after a single iteration, with offsets grouped by destination bank. -/
private structure Writes (p : Plan) (v : Bank D) (j : ℕ) (w : Bank D) : Prop where
  frame : Preserves v w ["H","Q","R","V"]
  train : w "H" = Function.update (v "H") (p.T + j) (v "H" j)
  queue : w "Q" = Function.update (v "Q") j (v "X" j + v "B" 0)
  right : w "R" = Function.update (Function.update (v "R") (p.T + j) (v "Y" j))
    (p.T + span p + j) 0
  scale : w "V" = Function.update (Function.update (v "V") j (v "Y" j)) (span p + j) 0

private theorem writeStep (hp : Params D p e) (j : ℕ) (hj : j < span p)
    (v : Bank D) (vo : v "O" 0 = 0) :
    ∃ w, Runs D κ p (bindVar e "c" j) fillBody v w ∧ Writes p v j w := by
  have ht := T_le_span p
  let f := bindVar e "c" j
  have hO : Loc D κ p f (ptr "O") 0 := atPtr (by decide)
  have plain (b : String) (hb : b ∈ localNames) : Loc D κ p f (cell b) j :=
    atCell hb (Nat.zero_add _) (by omega)
  have offset (b : String) (hb : b ∈ localNames) :
      Loc D κ p f (cell b "c" "T") (p.T + j) :=
    atCell hb (congrArg (· + j) hp.t) (by omega)
  have hR : Loc D κ p f (cell "R" "c" (.add "T" "F")) (p.T + span p + j) :=
    atCell (by decide) (congrArg (· + j) (congrArg₂ Nat.add hp.t hp.f)) (by omega)
  have hV : Loc D κ p f (cell "V" "c" "F") (span p + j) :=
    atCell (by decide) (congrArg (· + j) hp.f) (by omega)
  have hY := plain "Y" (by decide)
  refine ⟨_, Runs.cons (move (offset "H" (by decide)) (plain "H" (by decide)) rfl)
    (.cons (addBias (hp.bind "c" j (by decide)) (plain "Q" (by decide))
      (plain "X" (by decide)) (x := v "X" j) (b := v "B" 0) ?_ ?_)
    (.cons (move (offset "R" (by decide)) hY (a := v "Y" j) ?_)
    (.cons (move hR hO (a := 0) ?_)
    (.cons (move (plain "V" (by decide)) hY (a := v "Y" j) ?_)
    (.cons (move hV hO (a := 0) ?_) .nil))))), ?_⟩
  · simp [cell, put]
  · simp [cell, put]
  · simp [cell, put]
  · simp [cell, ptr, put, vo]
  · simp [cell, put]
  · simp [cell, ptr, put, vo]
  constructor
  · intro b hb
    simp at hb
    simp [cell, put, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  all_goals simp [cell, put]

/-- The first T pulse entries and the Q and R boundary ranges are established
before the loop. Every iteration extends the pulse by one and stages one pair. -/
private structure Filling (p : Plan) (s : Bank D) (n : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v ["O","B","H","R","Q","V"]
  zero : v "O" 0 = 0
  biasB : v "B" 0 = (bias p.T : ZMod D.q)
  train : ∀ i < p.T + n, v "H" i = if i % p.T = 0 then 1 else 0
  tailQ : ∀ i < p.T, v "Q" (span p + i) = 0
  leadR : ∀ i < p.T, v "R" i = 0
  staged : ∀ i < n, v "Q" i = s "X" i + (bias p.T : ZMod D.q) ∧
    v "R" (p.T + i) = s "Y" i ∧ v "R" (p.T + span p + i) = 0 ∧
    v "V" i = s "Y" i ∧ v "V" (span p + i) = 0

private theorem extend {j : ℕ} {v w : Bank D} (hj : j < span p)
    (hv : Filling p s j v) (hw : Writes p v j w) : Filling p s (j+1) w := by
  have ht := p.T_pos
  constructor
  · intro b hb
    rw [hw.frame b (by simp at hb; simp [hb]), hv.frame b hb]
  · rw [hw.frame "O" (by decide), hv.zero]
  · rw [hw.frame "B" (by decide), hv.biasB]
  · intro i hi
    rw [hw.train]
    by_cases h : i = p.T + j
    · subst i
      rw [Function.update_self, hv.train j (by omega), Nat.add_mod_left]
    · rw [Function.update_of_ne h, hv.train i (by omega)]
  · intro i hi
    rw [hw.queue, Function.update_of_ne (by omega : span p + i ≠ j), hv.tailQ i hi]
  · intro i hi
    rw [hw.right, Function.update_of_ne (by omega : i ≠ p.T + span p + j),
      Function.update_of_ne (by omega : i ≠ p.T + j), hv.leadR i hi]
  · intro i hi
    rw [hw.queue, hw.right, hw.scale]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · rw [Function.update_of_ne h.ne,
        Function.update_of_ne (by omega : p.T + i ≠ p.T + span p + j),
        Function.update_of_ne (by omega : p.T + i ≠ p.T + j),
        Function.update_of_ne (by omega : p.T + span p + i ≠ p.T + span p + j),
        Function.update_of_ne (by omega : p.T + span p + i ≠ p.T + j),
        Function.update_of_ne (by omega : i ≠ span p + j),
        Function.update_of_ne (by omega : span p + i ≠ span p + j),
        Function.update_of_ne (by omega : span p + i ≠ j)]
      simpa [h.ne] using hv.staged i h
    · rw [Function.update_of_ne (by omega : p.T + i ≠ p.T + span p + i),
        Function.update_of_ne (by omega : i ≠ span p + i)]
      simp [hv.frame "X" (by decide), hv.frame "Y" (by decide), hv.biasB]

private def beforeFill : List Node :=
  scalars ++ [.loop "c" "T" clearBody, .copy (ptr "H") (ptr "U") 1]

private theorem seed (hp : Params D p e) (hu : s "U" 0 = 1) :
    ∃ v, Runs D κ p e (.seq beforeFill) s v ∧ Filling p s 0 v := by
  obtain ⟨a, ra, fa, ao, ab⟩ := stageScalars (κ := κ) hp hu
  obtain ⟨c, rc, hc⟩ := clearLoop (κ := κ) hp ao
  have cu : c "U" 0 = 1 := by
    rw [hc.frame "U" (by decide), fa "U" (by decide), hu]
  have rh : Runs D κ p e (.copy (ptr "H") (ptr "U") 1) c (put c "H" 0 1) :=
    move (atPtr (by decide)) (atPtr (by decide)) cu
  refine ⟨_, Runs.append ra (.cons rc (.cons rh .nil)), ?_⟩
  constructor
  · intro b hb
    have fc := hc.frame b (by simp at hb; simp [hb])
    have fs := fa b (by simp at hb; simp [hb])
    simp at hb
    simp [put, hb, fc, fs]
  · simp [put, hc.frame "O" (by decide), ao]
  · simp [put, hc.frame "B" (by decide), ab]
  · intro i hi
    have h : i < p.T := by omega
    by_cases hz : i = 0
    · subst i
      simp [put]
    · simp [put, hz, Nat.mod_eq_of_lt h, hc.lowH i h]
  · simpa [put] using hc.highQ
  · simpa [put] using hc.lowR
  · simp

private theorem fillLoop (hp : Params D p e) {a : Bank D} (ha : Filling p s 0 a) :
    ∃ v, Runs D κ p e (.loop "c" "F" fillBody) a v ∧ Filling p s (span p) v := by
  refine Runs.loop_inv (I := Filling p s) (n := span p) hp.f ha ?_
  intro j hj v hv
  obtain ⟨w, r, hw⟩ := writeStep (κ := κ) hp j hj v hv.zero
  exact ⟨w, r, extend hj hv hw⟩

private theorem copyLive (hp : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.copy (ptr "L") (ptr "Q") "T") s t ∧
    Preserves s t ["L"] ∧ ∀ i < p.T, t "L" i = s "Q" i := by
  have fits (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) p.T := by
    change 0 + p.T ≤ cap D p b ∧ 0 < p.T
    rw [localCap hb]
    have := T_le_span p
    have := p.T_pos
    omega
  refine ⟨_, Runs.copy (n := p.T) hp.t (fits "L" (by decide)) (fits "Q" (by decide)), ?_, ?_⟩
  · intro b hb
    simp at hb
    simp [writeRange, ptr, hb]
  · intro i hi
    change writeRange s "L" 0 p.T (fun j => s "Q" (0+j)) "L" i = s "Q" i
    simp [writeRange, hi]

private theorem clearAcc (hp : Params D p e) (ho : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" (.mul 2 "F") (.copy (cell "A") (ptr "O") 1)) s t ∧
    Preserves s t ["A"] ∧ ∀ i < 2 * span p, t "A" i = 0 := by
  refine Runs.loop_inv (I := fun n v => Preserves s v ["A"] ∧ ∀ i < n, v "A" i = 0)
    (n := 2 * span p) (congrArg (2 * ·) hp.f) ⟨fun _ _ => rfl, by simp⟩ ?_
  rintro j hj v ⟨fr, hv⟩
  have hA : Loc D κ p (bindVar e "c" j) (cell "A") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have vo : v "O" 0 = 0 := by rw [fr "O" (by decide), ho]
  refine ⟨_, move hA (atPtr (b := "O") (by decide)) vo, ?_, ?_⟩
  · intro b hb
    have h := fr b hb
    simp at hb
    simp [cell, put, hb, h]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv i h]
    · simp [cell, put]

private theorem paddedRead {α : Type} [Zero α] {n m : ℕ} {v f : ℕ → α}
    (low : ∀ i < n, v i = f i) (high : ∀ i < m, v (n+i) = 0) :
    ∀ i < n + m, v i = if i < n then f i else 0 := by
  intro i hi
  split
  · exact low i ‹_›
  · have h := high (i-n) (by omega)
    rw [Nat.add_sub_of_le (by omega : n ≤ i)] at h
    exact h

private theorem finish {v l t : Bank D} (hv : Filling p s (span p) v)
    (fl : Preserves v l ["L"]) (live : ∀ i < p.T, l "L" i = v "Q" i)
    (fa : Preserves l t ["A"]) (acc : ∀ i < 2 * span p, t "A" i = 0) :
    Started p s t := by
  constructor
  · intro b hb
    simp at hb
    rw [fa b (by simp [hb]), fl b (by simp [hb]), hv.frame b (by simp [hb])]
  · rw [fa "O" (by decide), fl "O" (by decide), hv.zero]
  · rw [fa "H" (by decide), fl "H" (by decide), Nat.add_comm (span p)]
    exact hv.train
  · rw [fa "Q" (by decide), fl "Q" (by decide)]
    exact paddedRead (fun i hi => (hv.staged i hi).1) hv.tailQ
  · rw [fa "L" (by decide), fa "Q" (by decide), fl "Q" (by decide)]
    exact live
  · rw [fa "R" (by decide), fl "R" (by decide)]
    exact hv.leadR
  · rw [fa "R" (by decide), fl "R" (by decide), two_mul]
    refine paddedRead (v := fun i => v "R" (p.T + i)) (fun i hi => (hv.staged i hi).2.1) ?_
    intro i hi
    simpa only [Nat.add_assoc] using (hv.staged i hi).2.2.1
  · rw [fa "V" (by decide), fl "V" (by decide), two_mul]
    exact paddedRead (fun i hi => (hv.staged i hi).2.2.2.1)
      (fun i hi => (hv.staged i hi).2.2.2.2)
  · exact acc

end StartProof

open StartProof in
/-- Execute the exact startup sequence from any bank with a unit at U[0]. -/
theorem init_grid : StartSpec := by
  intro D κ p e s hp hu
  obtain ⟨a, ra, ha⟩ := seed (κ := κ) hp hu
  obtain ⟨v, rv, hv⟩ := fillLoop (κ := κ) hp ha
  obtain ⟨l, rl, fl, live⟩ := copyLive (κ := κ) hp v
  have lo : l "O" 0 = 0 := by rw [fl "O" (by decide), hv.zero]
  obtain ⟨t, rt, fa, acc⟩ := clearAcc (κ := κ) hp lo
  exact ⟨t, Runs.append ra (.cons rv (.cons rl (.cons rt .nil))), finish hv fl live fa acc⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
