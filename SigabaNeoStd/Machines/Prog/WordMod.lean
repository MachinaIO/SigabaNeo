import SigabaNeoStd.Machines.Prog.ExactComponent

/-!
# Data-oblivious modular word arithmetic in the tape language

Words are big-endian (`bitsVal`), as the Component tape convention (`SigabaNeo.Circuit.Component.bitsBE`). Every
program here is a fixed sequence of column primitives with at most balanced bit branches, so it is
oblivious (`Prog.Obl`): its exact running time depends only on the word lengths.

* `bitsVal_bitsBE`, `eq_bitsBE`: the Component encoding and its value.
* `keepOp`, `takeOp'`: the digit operations keeping the first word, or taking the second.
* `condSub t q c`: the conditional subtraction `t := t mod q` for `t < 2 q`, through the sign of
  `t - q` in one more bit than `q` needs; it branches on that sign between two primitives with the
  same skeleton.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

/-! ### Values of big-endian words -/

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

@[simp] theorem bitsVal_cons_false (l : List Bool) : bitsVal (false :: l) = bitsVal l := by
  simp [bitsVal]

theorem bitsBE_succ (w x : ℕ) :
    Circuit.Component.bitsBE (w + 1) x = x.testBit w :: Circuit.Component.bitsBE w x := by
  simp [Circuit.Component.bitsBE, List.range_succ]

theorem bitsVal_bitsBE (w x : ℕ) : bitsVal (Circuit.Component.bitsBE w x) = x % 2 ^ w := by
  induction w with
  | zero => simp [Circuit.Component.bitsBE, Nat.mod_one]
  | succ w ih =>
    rw [bitsBE_succ, bitsVal, Circuit.Component.length_bitsBE, ih, Nat.toNat_testBit, Nat.mod_pow_succ]
    rw [Nat.mul_comm]; exact Nat.add_comm _ _

/-- Words of equal length with equal values are equal. -/
theorem eq_of_bitsVal_eq : ∀ {a b : List Bool}, a.length = b.length → bitsVal a = bitsVal b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hv => by
    have hl : a.length = b.length := by simpa using h
    have ha := bitsVal_lt a
    have hb := bitsVal_lt b
    simp only [bitsVal, hl] at hv
    rw [hl] at ha
    have hxy : x = y := by
      cases x <;> cases y <;> simp at hv ⊢ <;> omega
    subst hxy
    have : bitsVal a = bitsVal b := by omega
    rw [eq_of_bitsVal_eq hl this]

/-- A word of length `w` and value `x` is the encoding of `x`. -/
theorem eq_bitsBE {l : List Bool} {w x : ℕ} (hl : l.length = w) (hv : bitsVal l = x) :
    l = Circuit.Component.bitsBE w x := by
  have hx : x < 2 ^ w := hv ▸ hl ▸ bitsVal_lt l
  refine eq_of_bitsVal_eq (by simp [hl]) ?_
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hx, hv]

/-- The first digit of a word of length `n + 1` is its sign: whether its value is at least `2^n`. -/
theorem hd_eq_true_iff {l : List Bool} {n : ℕ} (hl : l.length = n + 1) :
    hd l = true ↔ 2 ^ n ≤ bitsVal l := by
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl
    | cons x l' => exact ⟨x, l', rfl⟩
  have hl' : l.length = n := by simpa using hl
  have := bitsVal_lt l
  rw [hl'] at this
  cases x
  · simp [hd, bitsVal, hl']; omega
  · simp [hd, bitsVal, hl']

/-- Dropping leading digits of a small word keeps its value. -/
theorem bitsVal_drop : ∀ (n : ℕ) (l : List Bool), bitsVal l < 2 ^ (l.length - n) →
    bitsVal (l.drop n) = bitsVal l
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, x :: l, h => by
    have hb : bitsVal (x :: l) = bitsVal l := by
      cases x
      · simp
      · exfalso
        simp only [bitsVal, Bool.toNat_true, one_mul, List.length_cons] at h
        have : 2 ^ (l.length + 1 - (n + 1)) ≤ 2 ^ l.length := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    rw [List.drop_succ_cons, hb]
    refine bitsVal_drop n l ?_
    rw [← hb]
    simpa using h

/-! ### Selecting a word -/

/-- Keep the digit of the first word. -/
def keepOp : DigitOp := fun x _ _ => (x, false)

/-- Take the digit of the second word. -/
def takeOp' : DigitOp := fun _ y _ => (y, false)

theorem carryOp_keepOp : ∀ xs ys : List Bool, (carryOp keepOp xs ys).2 = xs
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, keepOp]
    rw [carryOp_keepOp xs]

theorem carryOp_takeOp' : ∀ xs ys : List Bool, xs.length = ys.length →
    (carryOp takeOp' xs ys).2 = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, takeOp', List.headD_cons, List.tail_cons]
    rw [carryOp_takeOp' xs ys (by simpa using h)]

/-! ### Addition and subtraction of padded words -/

theorem bitsVal_carryOp_add {a b : List Bool} (h : a.length = b.length)
    (hlt : bitsVal a + bitsVal b < 2 ^ a.length) :
    bitsVal (carryOp addBit a b).2 = bitsVal a + bitsVal b := by
  rw [bitsVal_add a b h, Nat.mod_eq_of_lt hlt]

theorem bitsVal_carryOp_sub_of_le {a b : List Bool} (h : a.length = b.length)
    (hle : bitsVal b ≤ bitsVal a) :
    bitsVal (carryOp subBit a b).2 = bitsVal a - bitsVal b := by
  have := bitsVal_sub a b h
  have ha := bitsVal_lt a
  have : ((bitsVal a : ℤ) - bitsVal b) % 2 ^ a.length = bitsVal a - bitsVal b :=
    Int.emod_eq_of_lt (by omega) (by
      have : (bitsVal a : ℤ) < 2 ^ a.length := by exact_mod_cast ha
      omega)
  omega

theorem bitsVal_carryOp_sub_of_lt {a b : List Bool} (h : a.length = b.length)
    (hlt : bitsVal a < bitsVal b) :
    bitsVal (carryOp subBit a b).2 + bitsVal b = bitsVal a + 2 ^ a.length := by
  have := bitsVal_sub a b h
  have hb := bitsVal_lt b
  rw [← h] at hb
  have hb' : (bitsVal b : ℤ) < 2 ^ a.length := by exact_mod_cast hb
  have e : ((bitsVal a : ℤ) - bitsVal b + 2 ^ a.length) % 2 ^ a.length =
      bitsVal a - bitsVal b + 2 ^ a.length := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.add_emod_right] at e
  rw [e] at this
  have : (bitsVal (carryOp subBit a b).2 : ℤ) + bitsVal b = bitsVal a + 2 ^ a.length := by
    rw [this]; ring
  exact_mod_cast this

/-! ### Conditional subtraction -/

namespace Prog

/-- `t := t mod q` for `t < 2 q`, on words of equal length `n + 1` with `q < 2^n`, using the blank
scratch tape `c`: `c := t - q`; on a negative difference (first digit `1`) take `t` back. -/
def condSub (t q c : Fin k) : Prog k :=
  seq (prim (.copy c t)) <| seq (sub c q) <|
    seq (ifBit c (prim (.carry takeOp' c t)) (prim (.carry keepOp c t))) <|
      seq (prim (.copy t c)) (prim (.clear c))

theorem wf_condSub (t q c : Fin k) : (condSub t q c).WF :=
  ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩

theorem coinFree_condSub (t q c : Fin k) : (condSub t q c).CoinFree := rfl

theorem obl_condSub (t q c : Fin k) : (condSub t q c).Obl :=
  .seq (.prim _) (.seq (.prim _) (.seq (.ifBit _ (.prim _) (.prim _) rfl)
    (.seq (.prim _) (.prim _))))

/-- **Conditional subtraction.** On words `s t`, `s q` of length `n + 1` with `s q < 2^n` and
`s t < 2 (s q)`, the tape `t` ends with a word of length `n + 1` and value `s t mod s q`; the
scratch tape `c` ends blank, every other tape is unchanged. -/
theorem run_condSub {t q c : Fin k} (htq : t ≠ q) (htc : t ≠ c) (hqc : q ≠ c) (s : Store k)
    {n : ℕ} (hlt : (s t).length = n + 1) (hlq : (s q).length = n + 1)
    (hq : bitsVal (s q) < 2 ^ n) (ht : bitsVal (s t) < 2 * bitsVal (s q)) :
    ∃ r : List Bool, r.length = n + 1 ∧ bitsVal r = bitsVal (s t) % bitsVal (s q) ∧
      run (condSub t q c) s = Function.update (Function.update s c []) t r := by
  set d := (carryOp subBit (s t) (s q)).2 with hdef
  have hdl : d.length = n + 1 := by simp [hdef, hlt]
  have hlen : (s t).length = (s q).length := by rw [hlt, hlq]
  have hw : ∀ (s' : Store k) v, Function.update (Function.update s' c v) c [] =
      Function.update s' c [] := fun _ _ => Function.update_idem _ _ _
  by_cases hge : bitsVal (s q) ≤ bitsVal (s t)
  · -- no borrow: the difference is the residue
    have hdv : bitsVal d = bitsVal (s t) - bitsVal (s q) := bitsVal_carryOp_sub_of_le hlen hge
    have hsign : hd d = false := by
      rw [Bool.eq_false_iff, ne_eq, hd_eq_true_iff hdl]; omega
    refine ⟨d, hdl, ?_, ?_⟩
    · rw [hdv, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    · simp only [condSub, run_seq, run_prim, Prim.apply, Function.update_self,
        Function.update_of_ne hqc, run_ifBit, Function.update_of_ne htc, Function.update_idem,
        ← hdef, hsign, Bool.false_eq_true, ite_false, carryOp_keepOp]
      funext i
      by_cases hi : i = c
      · subst hi; simp [Function.update_of_ne htc.symm]
      · by_cases hit : i = t
        · subst hit; simp [hi]
        · simp [hi, hit]
  · -- borrow: keep `t`
    push Not at hge
    have hdv := bitsVal_carryOp_sub_of_lt hlen hge
    have hsign : hd d = true := by
      rw [hd_eq_true_iff hdl]; rw [← hdef, hlt, pow_succ] at hdv; omega
    refine ⟨s t, hlt, (Nat.mod_eq_of_lt hge).symm, ?_⟩
    simp only [condSub, run_seq, run_prim, Prim.apply, Function.update_self,
      Function.update_of_ne hqc, run_ifBit, Function.update_of_ne htc, Function.update_idem,
      ← hdef, hsign, ite_true, carryOp_takeOp' d (s t) (by rw [hdl, hlt])]
    funext i
    by_cases hi : i = c
    · subst hi; simp [Function.update_of_ne htc.symm]
    · by_cases hit : i = t
      · subst hit; simp [hi]
      · simp [hi, hit]

/-! ### Straight sequences -/

/-- The sequence `p; q₁; …; qₙ`. -/
def seqs (p : Prog k) : List (Prog k) → Prog k
  | [] => p
  | q :: qs => seq p (seqs q qs)

@[simp] theorem run_seqs_nil (p : Prog k) (s : Store k) : run (seqs p []) s = run p s := rfl

@[simp] theorem run_seqs_cons (p q : Prog k) (qs : List (Prog k)) (s : Store k) :
    run (seqs p (q :: qs)) s = run (seqs q qs) (run p s) := rfl

theorem wf_seqs {p : Prog k} (hp : p.WF) : ∀ {qs : List (Prog k)}, (∀ q ∈ qs, q.WF) →
    (seqs p qs).WF
  | [], _ => hp
  | q :: qs, h => ⟨hp, wf_seqs (h q (by simp)) fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

theorem coinFree_seqs {p : Prog k} (hp : p.CoinFree) : ∀ {qs : List (Prog k)},
    (∀ q ∈ qs, q.CoinFree) → (seqs p qs).CoinFree
  | [], _ => hp
  | q :: qs, h => by
    show (p.coinFreeB && (seqs q qs).coinFreeB) = true
    rw [Bool.and_eq_true]
    exact ⟨hp, coinFree_seqs (h q (by simp)) fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

theorem obl_seqs {p : Prog k} (hp : p.Obl) : ∀ {qs : List (Prog k)}, (∀ q ∈ qs, q.Obl) →
    (seqs p qs).Obl
  | [], _ => hp
  | q :: qs, h => .seq hp (obl_seqs (h q (by simp)) fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The first part of a sequence takes at least its own time. -/
theorem le_exactTime_seqs (p q : Prog k) (qs : List (Prog k)) (s : Store k) :
    exactTime p s ≤ exactTime (seqs p (q :: qs)) s :=
  le_exactTime_seq_left _ _ _

end Prog


end SigabaNeo.Tape
