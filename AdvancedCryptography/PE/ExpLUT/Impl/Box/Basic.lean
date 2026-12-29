import SigabaNeoStd.Machines.ComponentMachine.Time
import PE.ExpLUT.Impl.Words.Cond

/-!
# Generic blocks for the box test and the monomial machines

* Digit operations: `notOp` (the bitwise complement, `carryOp_notOp`) and `ltOp`, whose every
  digit is the outgoing borrow of a subtraction, so that the first digit of `carryOp ltOp a b` is
  the comparison `a < b` (`hd_carryOp_ltOp`); `takeOp'` on a longer second word takes its first
  digits (`carryOp_takeOp'_take`).
* Lengths: `le_lenBound`, and `maxLe_lenBound`: a coin-free program keeps every intermediate word
  within its length bound `lenBound p L`; `iterMax_le_of_add`: a loop whose body lengthens the
  words by at most `c` per round.
* Charged time: `cnt_loop_prim` (a loop of one primitive), `cnt_ifBit_prims` (a bit branch between
  two primitives), and `iterate_preserves` (the tapes a loop body leaves alone keep their word in
  every round).
-/

namespace SigabaNeo.ComponentMachines.ExpLUTBox

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Digit operations -/

/-- The complement of the digit of the first word. -/
def notOp : DigitOp := fun x _ _ => (!x, false)

theorem carryOp_notOp : ∀ xs ys : List Bool, (carryOp notOp xs ys).2 = xs.map not
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, notOp, List.map_cons]
    rw [carryOp_notOp xs]

/-- Every digit is the outgoing borrow of the subtraction of the second word from the first. -/
def ltOp : DigitOp := fun x y c => ((subBit x y c).2, (subBit x y c).2)

theorem carryOp_ltOp_fst : ∀ xs ys : List Bool, (carryOp ltOp xs ys).1 = (carryOp subBit xs ys).1
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, ltOp]
    rw [carryOp_ltOp_fst xs]

/-- **The comparison**: the first digit of `carryOp ltOp a b` is `a < b`, for words of equal
length. -/
theorem hd_carryOp_ltOp {a b : List Bool} (h : a.length = b.length) (ha : a ≠ []) :
    hd (carryOp ltOp a b).2 = decide (bitsVal a < bitsVal b) := by
  rw [← subC_borrow a b h]
  match a, ha with
  | x :: xs, _ =>
    simp only [carryOp, ltOp, hd_cons]
    rw [carryOp_ltOp_fst xs]

theorem carryOp_takeOp'_take : ∀ (xs ys : List Bool), xs.length ≤ ys.length →
    (carryOp takeOp' xs ys).2 = ys.take xs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, takeOp', List.headD_cons, List.tail_cons, List.length_cons,
      List.take_succ_cons]
    rw [carryOp_takeOp'_take xs ys (by simpa using h)]

/-! ### Lengths -/

theorem le_lenBound : ∀ (p : Prog k) (L : ℕ), L ≤ lenBound p L
  | .prim _, L => Nat.le_add_right _ _
  | .coin _, L => Nat.le_succ _
  | .seq p q, L => (le_lenBound p L).trans (le_lenBound q _)
  | .ifBlank _ p _, L => (le_lenBound p L).trans (le_max_left _ _)
  | .ifBit _ p _, L => (le_lenBound p L).trans (le_max_left _ _)
  | .loop _ body, L => by
    have := le_iterMax (lenBound body) (L := L) (j := 0) (Nat.zero_le _)
    simpa [lenBound] using this

theorem maxLe_mono {M M' : ℕ} (hm : M ≤ M') : ∀ {p : Prog k} {s : Store k}, MaxLe M p s →
    MaxLe M' p s
  | .prim _, _, h => le_trans h hm
  | .coin _, _, h => le_trans h hm
  | .seq _ _, _, h => ⟨maxLe_mono hm h.1, maxLe_mono hm h.2⟩
  | .ifBlank i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .ifBit i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .loop _ _, _, h => fun j hj => ⟨(h j hj).1.trans hm, maxLe_mono hm (h j hj).2⟩

theorem maxLen_iterate_le (i : Fin k) (body : Prog k) (hc : body.CoinFree) (s : Store k) {L : ℕ}
    (hs : maxLen s ≤ L) : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ (lenBound body)^[j] L
  | 0 => hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', roundStep]
    exact maxLen_run_le body hc ((maxLen_tailAt i _).trans (maxLen_iterate_le i body hc s hs j))

/-- **A coin-free program keeps every intermediate word within its length bound.** -/
theorem maxLe_lenBound : ∀ (p : Prog k), p.CoinFree → ∀ (L : ℕ) (s : Store k), maxLen s ≤ L →
    MaxLe (lenBound p L) p s
  | .prim _, _, L, s, hs => hs.trans (Nat.le_add_right _ _)
  | .coin _, _, L, s, hs => hs.trans (Nat.le_succ _)
  | .seq p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    exact ⟨maxLe_mono (le_lenBound q _) (maxLe_lenBound p hc.1 L s hs),
      maxLe_lenBound q hc.2 _ _ (maxLen_run_le p hc.1 hs)⟩
  | .ifBlank i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .ifBit i p q, hc, L, s, hs => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [MaxLe, lenBound]
    split_ifs
    · exact maxLe_mono (le_max_left _ _) (maxLe_lenBound p hc.1 L s hs)
    · exact maxLe_mono (le_max_right _ _) (maxLe_lenBound q hc.2 L s hs)
  | .loop i body, hc, L, s, hs => by
    have hb : body.CoinFree := hc
    intro j hj
    have hjL : j < L := lt_of_lt_of_le hj ((length_le_maxLen s i).trans hs)
    have h1 := maxLen_iterate_le i body hb s hs j
    refine ⟨h1.trans (le_iterMax _ hjL.le), ?_⟩
    have h2 := maxLe_lenBound body hb _ _ ((maxLen_tailAt i _).trans h1)
    refine maxLe_mono ?_ h2
    have := le_iterMax (lenBound body) (L := L) (j := j + 1) (by omega)
    rwa [Function.iterate_succ_apply'] at this

/-- The rounds of a loop whose body lengthens the words by at most `c`. -/
theorem iterMax_le_of_add (g : ℕ → ℕ) (c : ℕ) (hg : ∀ L, g L ≤ L + c) (L : ℕ) :
    iterMax g L ≤ L + c * L := by
  have hit : ∀ j, g^[j] L ≤ L + c * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := hg (g^[j] L)
      rw [Nat.mul_succ]; omega
  refine Finset.sup_le fun j hj => ?_
  have := Finset.mem_range.mp hj
  have := hit j
  have : c * j ≤ c * L := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The iterates of a bound that adds at most `c`. -/
theorem iterate_le_of_add (g : ℕ → ℕ) (c : ℕ) (hg : ∀ L, g L ≤ L + c) (L : ℕ) :
    ∀ j, g^[j] L ≤ L + c * j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := hg (g^[j] L)
    have := iterate_le_of_add g c hg L j
    rw [Nat.mul_succ]; omega

theorem lenBound_loop_le (i : Fin k) (body : Prog k) (c : ℕ) (hl : ∀ x, lenBound body x ≤ x + c)
    (L : ℕ) : lenBound (.loop i body) L ≤ L + c * L :=
  iterMax_le_of_add _ c hl L

/-- The time bound of a loop whose body lengthens the words by at most `c` and takes at most
`a x + b` steps on words `x` long. -/
theorem timeBound_loop_le (i : Fin k) (body : Prog k) (c a b : ℕ)
    (hl : ∀ x, lenBound body x ≤ x + c) (ht : ∀ x, timeBound body x ≤ a * x + b) (L : ℕ) :
    timeBound (.loop i body) L ≤ L * ((2 + a) * (L + c * L) + b + 4) + 2 := by
  simp only [timeBound]
  have hs : (Finset.range L).sup (fun j => roundTime (timeBound body) ((lenBound body)^[j] L)) ≤
      (2 + a) * (L + c * L) + b + 3 := by
    refine Finset.sup_le fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have h1 := iterate_le_of_add _ c hl L j
    have h2 : c * j ≤ c * L := Nat.mul_le_mul_left _ hj.le
    have h3 := ht ((lenBound body)^[j] L)
    have h4 : (2 + a) * (lenBound body)^[j] L ≤ (2 + a) * (L + c * L) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [roundTime]
    nlinarith
  exact Nat.add_le_add_right (Nat.mul_le_mul_left L (by omega)) 2

/-! ### Charged time -/

/-- A loop of one primitive. -/
theorem cnt_loop_prim (M : ℕ) (i : Fin k) (p : Prim k) (s : Store k) :
    cnt M (.loop i (.prim p)) s =
      1 + if s i = [] then 1 else (s i).length * (2 * M + 4 + (2 * (M + p.pad) + 3)) :=
  cnt_loop_const M i _ s fun _ _ => rfl

/-- A bit branch between two primitives with the same padding. -/
theorem cnt_ifBit_prims (M : ℕ) (f : Fin k) (p q : Prim k) (h : p.pad = q.pad) (s : Store k) :
    cnt M (.ifBit f (.prim p) (.prim q)) s = 1 + (2 * (M + p.pad) + 3) := by
  simp only [cnt, h]; split_ifs <;> rfl

/-- The tapes that a loop body leaves alone keep their word in every round. -/
theorem iterate_preserves (i c : Fin k) (body : Prog k) (hb : body.CoinFree)
    (hp : body.Preserves c) (hic : i ≠ c) (s : Store k) :
    ∀ j, ((roundStep i body)^[j] s) c = s c
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hb hp, tailAt,
      Function.update_of_ne (Ne.symm hic), iterate_preserves i c body hb hp hic s j]

end SigabaNeo.ComponentMachines.ExpLUTBox
