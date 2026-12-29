import PE.ExpLUT.Impl.WordsFieldRun

/-!
# The `Field` machine against the Component

`run_prog_eq`: on admissible inputs the program leaves the outputs of `Field.meaning` on the
first tapes and blanks elsewhere.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords FieldSpec

namespace FieldTM

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Field.Admissible ps xs) :
    ∃ L Wl n j M x w l, ps = [L, Wl, n, j, M, x] ∧ xs = [w, [l]] ∧ w.length = L ∧
      (∀ y ∈ w, y < 2) ∧ l < 2 ^ Wl := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [L, Wl, n, j, M, x], [w, l], _, _ =>
    simp [Field, pt, Component.env, Size.eval, List.lookup] at hsh
    obtain ⟨⟨hw, hwb⟩, ⟨hl1, hlb⟩⟩ := hsh
    match l, hl1 with
    | [l], _ =>
      exact ⟨L, Wl, n, j, M, x, w, l, rfl, rfl, hw, fun y hy => Nat.lt_succ_of_le (hwb y hy), by simpa using hlb⟩

theorem inputStore_eq (L Wl n j M x l : ℕ) (w : List ℕ) :
    Field.inputStore 34 [L, Wl, n, j, M, x] [w, [l]] =
      ofList (l0 (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size Wl) Wl) (Component.bitsBE (Nat.size n) n)
        (Component.bitsBE (Nat.size j) j) (Component.bitsBE (Nat.size M) M) (Component.bitsBE (Nat.size x) x)
        (w.flatMap (Component.bitsBE 1)) (Component.bitsBE Wl l)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Field, pt, Component.env, Size.eval, List.lookup, l0]

theorem bitsBE_zero' (w : ℕ) : Component.bitsBE w 0 = List.replicate w false := by
  rw [Component.bitsBE, show (Nat.testBit 0) = fun _ => false from funext Nat.zero_testBit]
  simp

theorem flatMap_fit {M : ℕ} {f : List Bool} (h : f.length ≤ M) :
    (fit M (bitsToNats f)).flatMap (Component.bitsBE 1) = f ++ List.replicate (M - f.length) false := by
  have e : fit M (bitsToNats f) = bitsToNats (f ++ List.replicate (M - f.length) false) := by
    simp only [fit, bitsToNats, List.map_append, List.map_replicate, Bool.toNat_false,
      List.take_append, List.length_map, List.take_replicate]
    rw [List.take_of_length_le (by simp; omega), show min (M - f.length) M = M - f.length by omega]
  rw [e, Ops.flatMap_bitsToNats]

theorem flatMap_zeros (M : ℕ) : (zeros M).flatMap (Component.bitsBE 1) = List.replicate M false := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [zeros, List.replicate_succ, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem ofList_outL (b : Bool) (y k : List Bool) :
    (ofList (outL b y k) : Tape.Store 34) = ofList [if b then y else R y, if b then k else R k, [b]] := by
  funext i
  fin_cases i <;> rfl

theorem take_min_eq {L l : ℕ} {W : List Bool} (h : W.length = L) : W.take (min L l) = W.take l := by
  by_cases hl : l ≤ L
  · rw [min_eq_right hl]
  · rw [min_eq_left (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- **The end**: the outputs from the invariant after the last round. -/
theorem final_eq {L Wl n j M x l : ℕ} {w : List ℕ} {c : Cs} {m : MS} {wj wn : ℕ}
    (hc : CsOk c Wl wj wn) (hn : n < 2 ^ wn) (hwl : w.length = L)
    (h : Inv Wl wj wn M l j n (natsToBits w) L m) (hx1 : c.x1 = decide (x = 1))
    (hu : c.u = List.replicate M true) :
    (ofList (outL (okv c m) (rstep^[c.u.length] (m.y, m.q)).1 m.kc) : Tape.Store 34) =
      Field.outputStore0 34 [L, Wl, n, j, M, x] (Field.meaning [L, Wl, n, j, M, x] [w, [l]] []) := by
  have hWl : (natsToBits w).length = L := by rw [Ops.length_natsToBits, hwl]
  rw [okv_eq hc hn h hx1, ofList_outL, hu, List.length_replicate]
  have hp : pAt j l (natsToBits w) L =
      ((natsToBits (fit L w)).take l).foldl (pstep j) ⟨false, false, 0, []⟩ := by
    rw [pAt, take_min_eq hWl, Ops.fit_of_length hwl]
  have hy := h.y
  have hq := h.q
  have hkc := h.kc
  generalize pAt j l (natsToBits w) L = p at hp hy hq hkc
  show _ = ofList (Field.words [L, Wl, n, j, M, x] Field.outputs
    (match field? n j M x ((natsToBits (fit L w)).take l) with
      | some f => [fit M (bitsToNats f), [f.length % 2 ^ Wl], [1]]
      | none => [zeros M, [0], [0]]))
  rw [field?_eq]
  dsimp only
  rw [← hp]
  by_cases hok : (!p.d && !p.o && decide (p.t = n) && decide (j < n) && lenOk M x p.f) = true
  · simp only [hok, ↓reduceIte]
    have hfM : p.f.length ≤ M := by
      simp only [lenOk, Bool.and_eq_true] at hok
      have := hok.2
      split_ifs at this <;> simp at this <;> omega
    have hy' : m.y = List.replicate (M - p.f.length) false ++ p.f := by
      rw [hy, List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
    have hq' : m.q = List.replicate (M - p.f.length) true ++ List.replicate p.f.length false := by
      rw [hq, min_eq_left hfM]
    rw [hy', hq', rstep_iter, show M - p.f.length - M = 0 by omega,
      show min M (M - p.f.length) = M - p.f.length by omega]
    simp [Component.words, Field, pt, Component.env, Size.eval, List.lookup, flatMap_fit hfM, hkc, bitsBE_mod']
    rfl
  · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte]
    have hyl : (rstep^[M] (m.y, m.q)).1.length = M := by
      rw [length_rstep_iter, hy]; simp
    simp only [R, hyl, hkc, Component.length_bitsBE]
    simp [Component.words, Field, pt, Component.env, Size.eval, List.lookup, flatMap_zeros, bitsBE_zero']

theorem x1_eq (x : ℕ) : decide (Component.bitsBE (Nat.size x) x = [true]) = decide (x = 1) := by
  by_cases hx : x = 1
  · subst hx; decide
  · have : Component.bitsBE (Nat.size x) x ≠ [true] := fun h => hx (by
      have := bitsVal_bitsBE_size x
      rw [h] at this
      simpa [bitsVal] using this.symm)
    simp [this, hx]

theorem inv0 (Wl M l j n : ℕ) (W : List Bool) (hl : l < 2 ^ Wl) :
    Inv Wl (Nat.size j) (Nat.size n) M l j n W 0
      ⟨W, Component.bitsBE Wl l, Component.bitsBE (Nat.size j) j, Component.bitsBE (Nat.size n) n,
        R (Component.bitsBE Wl l), List.replicate M false, List.replicate M true,
        false, false, false, false, false, false⟩ where
  w := rfl
  lcl := Component.length_bitsBE _ _
  lcv := by rw [Nat.add_zero, bitsVal_bitsBE, Nat.mod_mod, Nat.mod_eq_of_lt hl]
  e := by simp
  d := rfl
  o := rfl
  jl := Component.length_bitsBE _ _
  jv := by rw [bitsVal_bitsBE_size]; simp [pAt, Nat.mod_eq_of_lt (Nat.lt_size_self j)]
  uj := by simp [pAt]
  nl := Component.length_bitsBE _ _
  nv := by rw [bitsVal_bitsBE_size]; simp [pAt, Nat.mod_eq_of_lt (Nat.lt_size_self n)]
  un := by simp [pAt]
  kc := by simp [pAt, R, Component.length_bitsBE, bitsBE_zero']
  tl := by simp [pAt]
  y := by simp [pAt]
  q := by simp [pAt]

/-- **Correctness**: the program writes the outputs of `Field` on the first tapes. -/
theorem run_prog_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : Field.Admissible ps xs) :
    run prog (Field.inputStore 34 ps xs) = Field.outputStore0 34 ps (Field.meaning ps xs []) := by
  obtain ⟨L, Wl, n, j, M, x, w, l, rfl, rfl, hwl, hwb, hl⟩ := admissible hx
  rw [inputStore_eq, Ops.flatMap_bitsBE_one hwb]
  have hsetup := run_setup (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size Wl) Wl)
    (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size j) j) (Component.bitsBE (Nat.size M) M)
    (Component.bitsBE (Nat.size x) x) (natsToBits w) (Component.bitsBE Wl l)
  simp only [seqs, run_seq] at hsetup
  have hM := bitsVal_bitsBE_size M
  simp only [c0, m0, hM] at hsetup
  set c : Cs := ⟨Component.bitsBE (Nat.size L) L, Component.bitsBE (Nat.size Wl) Wl, Component.bitsBE (Nat.size M) M,
    Component.bitsBE (Nat.size x) x, R (Component.bitsBE Wl l), O (Component.bitsBE Wl l),
    R (Component.bitsBE (Nat.size j) j), O (Component.bitsBE (Nat.size j) j), R (Component.bitsBE (Nat.size n) n),
    O (Component.bitsBE (Nat.size n) n), List.replicate M true, natsToBits w,
    decide (Component.bitsBE (Nat.size x) x = [true])⟩ with hcdef
  have hc : CsOk c Wl (Nat.size j) (Nat.size n) :=
    ⟨by simp [c, Component.length_bitsBE], by simp [c, O, Component.length_bitsBE],
      by simp [c, Component.length_bitsBE], by simp [c, O, Component.length_bitsBE],
      by simp [c, Component.length_bitsBE], by simp [c, O, Component.length_bitsBE]⟩
  obtain ⟨hmain, hinv⟩ := run_main hc hl (Nat.lt_size_self j) (Nat.lt_size_self n)
    (inv0 Wl M l j n (natsToBits w) hl)
  simp only [prog, rest, seqs, run_seq]
  rw [hsetup, hmain, run_okP, run_rotL, run_outP]
  rw [Ops.length_natsToBits, hwl] at hinv ⊢
  exact final_eq hc (Nat.lt_size_self n) hwl hinv (x1_eq x) rfl

end FieldTM

end AdvancedCryptography.ExpLUT.Arch
