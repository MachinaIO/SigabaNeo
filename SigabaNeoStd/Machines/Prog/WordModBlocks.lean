import SigabaNeoStd.Machines.Prog.WordMod

/-!
# Blocks of modular word arithmetic

Oblivious tape programs on padded words: words of `n + 1` bits, with the modulus `q < 2^n` and
residues below `q`. Each block is parametric in its tapes, so programs for several Components are written
as sequences of blocks.

* `addModB x y q c`: `x := (x + y) mod q`.
* `subModB x y q c`: `x := (x + q - y) mod q`.
* `mulModB r a b q c n`: `r := a b mod q`, by Horner's rule over the bits of `b` (an unpadded word,
  consumed), most significant first: `w` rounds of a doubling and a conditional addition, each
  followed by a conditional subtraction. Every round has the same primitives, so the block is
  oblivious; it takes `Θ(w L)` steps for words of length at most `L`.

`c` is a blank scratch tape and `n` a blank counter tape.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

/-! ### Stores as lists -/

/-- The store holding the words of `l` on its first tapes. -/
def ofList (l : List (List Bool)) : Store k := fun i => l.getD i.val []

@[simp] theorem ofList_apply (l : List (List Bool)) (i : Fin k) : ofList l i = l.getD i.val [] :=
  rfl

theorem update_ofList (l : List (List Bool)) (j : Fin k) (v : List Bool) (h : j.val < l.length) :
    Function.update (ofList l) j v = ofList (l.set j.val v) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [List.getD_eq_getElem?_getD, h]
  · have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [hij, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm this)]

/-! ### More values of words -/

theorem bitsVal_append_one (l : List Bool) (x : Bool) :
    bitsVal (l ++ [x]) = 2 * bitsVal l + x.toNat := by
  induction l with
  | nil => simp [bitsVal]
  | cons y l ih =>
    simp only [List.cons_append, bitsVal, List.length_append, List.length_cons, List.length_nil,
      ih, pow_succ]
    ring

theorem bitsVal_take_succ {l : List Bool} {j : ℕ} (hj : j < l.length) :
    bitsVal (l.take (j + 1)) = 2 * bitsVal (l.take j) + (hd (l.drop j)).toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, bitsVal_append_one]
  congr
  rw [List.drop_eq_getElem_cons hj]
  rfl

/-- Doubling a word whose first digit is `0`: append a `0`, drop the first digit. -/
theorem bitsVal_shift {r : List Bool} {n : ℕ} (hl : r.length = n + 1) (hv : bitsVal r < 2 ^ n) :
    (r ++ [false]).tail.length = n + 1 ∧ bitsVal (r ++ [false]).tail = 2 * bitsVal r := by
  obtain ⟨x, r, rfl⟩ : ∃ x r', r = x :: r' := by
    cases r with
    | nil => simp at hl
    | cons x r' => exact ⟨x, r', rfl⟩
  have hl' : r.length = n := by simpa using hl
  cases x
  · simp only [List.cons_append, List.tail_cons, List.length_append, hl', List.length_cons,
      List.length_nil, bitsVal_cons_false, bitsVal_append_one, Bool.toNat_false, add_zero,
      true_and]
  · exfalso
    simp only [bitsVal, Bool.toNat_true, one_mul, hl'] at hv
    omega

namespace Prog

/-! ### Modular addition and subtraction -/

/-- `x := (x + y) mod q`. -/
def addModB (x y q c : Fin k) : Prog k := seq (add x y) (condSub x q c)

/-- `x := (x + q - y) mod q`. -/
def subModB (x y q c : Fin k) : Prog k := seq (add x q) (seq (sub x y) (condSub x q c))

theorem wf_addModB (x y q c : Fin k) : (addModB x y q c).WF := ⟨trivial, wf_condSub _ _ _⟩

theorem wf_subModB (x y q c : Fin k) : (subModB x y q c).WF :=
  ⟨trivial, trivial, wf_condSub _ _ _⟩

theorem coinFree_addModB (x y q c : Fin k) : (addModB x y q c).CoinFree := rfl
theorem coinFree_subModB (x y q c : Fin k) : (subModB x y q c).CoinFree := rfl

theorem obl_addModB (x y q c : Fin k) : (addModB x y q c).Obl := .seq (.prim _) (obl_condSub _ _ _)

theorem obl_subModB (x y q c : Fin k) : (subModB x y q c).Obl :=
  .seq (.prim _) (.seq (.prim _) (obl_condSub _ _ _))

/-- Writing `x` twice around a clear of `c`. -/
theorem update_update_update {x c : Fin k} (hxc : x ≠ c) (s : Store k) (u r : List Bool) :
    Function.update (Function.update (Function.update s x u) c []) x r =
      Function.update (Function.update s c []) x r := by
  rw [Function.update_comm hxc, Function.update_idem]

theorem run_addModB {x y q c : Fin k} (hxq : x ≠ q) (hxc : x ≠ c) (hqc : q ≠ c)
    (s : Store k) {n : ℕ} (hlx : (s x).length = n + 1) (hly : (s y).length = n + 1)
    (hlq : (s q).length = n + 1) (hq : bitsVal (s q) < 2 ^ n) (hx : bitsVal (s x) < bitsVal (s q))
    (hy : bitsVal (s y) < bitsVal (s q)) :
    ∃ r : List Bool, r.length = n + 1 ∧
      bitsVal r = (bitsVal (s x) + bitsVal (s y)) % bitsVal (s q) ∧
      run (addModB x y q c) s = Function.update (Function.update s c []) x r := by
  set u := (carryOp addBit (s x) (s y)).2 with hu
  have hul : u.length = n + 1 := by simp [hu, hlx]
  have huv : bitsVal u = bitsVal (s x) + bitsVal (s y) :=
    bitsVal_carryOp_add (by rw [hlx, hly]) (by rw [hlx, pow_succ]; omega)
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub hxq hxc hqc (Function.update s x u) (n := n)
    (by simpa using hul) (by simpa [Function.update_of_ne hxq.symm] using hlq)
    (by simpa [Function.update_of_ne hxq.symm] using hq)
    (by simp [Function.update_of_ne hxq.symm, huv]; omega)
  refine ⟨r, hrl, ?_, ?_⟩
  · simpa [Function.update_of_ne hxq.symm, huv] using hrv
  · rw [addModB, run_seq, run_prim, Prim.apply, ← hu, hrun, update_update_update hxc]

theorem run_subModB {x y q c : Fin k} (hxy : x ≠ y) (hxq : x ≠ q) (hxc : x ≠ c) (hqc : q ≠ c)
    (s : Store k) {n : ℕ} (hlx : (s x).length = n + 1) (hly : (s y).length = n + 1)
    (hlq : (s q).length = n + 1) (hq : bitsVal (s q) < 2 ^ n) (hx : bitsVal (s x) < bitsVal (s q))
    (hy : bitsVal (s y) < bitsVal (s q)) :
    ∃ r : List Bool, r.length = n + 1 ∧
      bitsVal r = (bitsVal (s x) + bitsVal (s q) - bitsVal (s y)) % bitsVal (s q) ∧
      run (subModB x y q c) s = Function.update (Function.update s c []) x r := by
  set u := (carryOp addBit (s x) (s q)).2 with hu
  have hul : u.length = n + 1 := by simp [hu, hlx]
  have huv : bitsVal u = bitsVal (s x) + bitsVal (s q) :=
    bitsVal_carryOp_add (by rw [hlx, hlq]) (by rw [hlx, pow_succ]; omega)
  set v := (carryOp subBit u (s y)).2 with hv
  have hvl : v.length = n + 1 := by simp [hv, hul]
  have hvv : bitsVal v = bitsVal (s x) + bitsVal (s q) - bitsVal (s y) := by
    rw [hv, bitsVal_carryOp_sub_of_le (by rw [hul, hly]) (by omega), huv]
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub hxq hxc hqc (Function.update s x v) (n := n)
    (by simpa using hvl) (by simpa [Function.update_of_ne hxq.symm] using hlq)
    (by simpa [Function.update_of_ne hxq.symm] using hq)
    (by simp [Function.update_of_ne hxq.symm, hvv]; omega)
  refine ⟨r, hrl, ?_, ?_⟩
  · simpa [Function.update_of_ne hxq.symm, hvv] using hrv
  · rw [subModB, run_seq, run_prim, Prim.apply, run_seq, run_prim, Prim.apply,
      Function.update_self, Function.update_of_ne hxy.symm, Function.update_idem, ← hu, ← hv, hrun,
      update_update_update hxc]

/-! ### Modular multiplication -/

/-- One round of Horner's rule: `r := 2 r mod q`; `r := r + a mod q` if the first bit of `b` is
`1` (else `r := r`, with the same primitives); drop that bit. -/
def hornerBody (r a b q c : Fin k) : Prog k :=
  seqs (prim (.snoc r false)) [prim (.tail r), condSub r q c,
    ifBit b (add r a) (prim (.carry keepOp r a)), prim (.tail b), condSub r q c]

/-- `r := a b mod q`, consuming the unpadded word `b`, with the scratch tape `c` and the counter
`n`. -/
def mulModB (r a b q c n : Fin k) : Prog k :=
  seq (prim (.copy r a)) <| seq (sub r a) <| seq (prim (.copy n b)) (loop n (hornerBody r a b q c))

theorem wf_hornerBody (r a b q c : Fin k) : (hornerBody r a b q c).WF :=
  ⟨trivial, trivial, wf_condSub _ _ _, ⟨trivial, trivial⟩, trivial, wf_condSub _ _ _⟩

theorem preserves_condSub {t q c i : Fin k} (hit : i ≠ t) (hic : i ≠ c) :
    (condSub t q c).Preserves i := by
  simp [condSub, Preserves, Prim.writes, hit, hic]

theorem preserves_hornerBody {r a b q c i : Fin k} (hir : i ≠ r) (hib : i ≠ b) (hic : i ≠ c) :
    (hornerBody r a b q c).Preserves i := by
  simp [hornerBody, seqs, condSub, Preserves, Prim.writes, hir, hib, hic]

theorem wf_mulModB {r a b q c n : Fin k} (hnr : n ≠ r) (hnb : n ≠ b) (hnc : n ≠ c) :
    (mulModB r a b q c n).WF :=
  ⟨trivial, trivial, trivial, wf_hornerBody _ _ _ _ _, preserves_hornerBody hnr hnb hnc⟩

theorem coinFree_mulModB (r a b q c n : Fin k) : (mulModB r a b q c n).CoinFree := rfl

theorem obl_hornerBody (r a b q c : Fin k) : (hornerBody r a b q c).Obl :=
  .seq (.prim _) (.seq (.prim _) (.seq (obl_condSub _ _ _) (.seq (.ifBit _ (.prim _) (.prim _) rfl)
    (.seq (.prim _) (obl_condSub _ _ _)))))

theorem obl_mulModB (r a b q c n : Fin k) : (mulModB r a b q c n).Obl :=
  .seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.loop _ (obl_hornerBody _ _ _ _ _))))

theorem horner_step (A V Q b : ℕ) : (2 * (A * V % Q) + b * A) % Q = A * (2 * V + b) % Q := by
  have h := (Nat.ModEq.mul_left 2 (Nat.mod_modEq (A * V) Q)).add_right (b * A)
  rw [show A * (2 * V + b) = 2 * (A * V) + b * A by ring]
  exact h

/-- The store of the Horner loop after `j` rounds. -/
def hornerStore (s : Store k) (r b n : Fin k) (R : List Bool) (j : ℕ) : Store k :=
  Function.update (Function.update (Function.update s r R) b ((s b).drop j)) n ((s b).drop j)

/-- **One round of Horner's rule.** -/
theorem roundStep_hornerStore {r a b q c n : Fin k} (hra : r ≠ a) (hrb : r ≠ b) (hrq : r ≠ q)
    (hrc : r ≠ c) (hrn : r ≠ n) (hab : a ≠ b) (hac : a ≠ c) (han : a ≠ n) (hbq : b ≠ q)
    (hbc : b ≠ c) (hbn : b ≠ n) (hqc : q ≠ c) (hqn : q ≠ n) (hcn : c ≠ n)
    (s : Store k) {m : ℕ} (hla : (s a).length = m + 1) (hlq : (s q).length = m + 1)
    (hq : bitsVal (s q) < 2 ^ m) (ha : bitsVal (s a) < bitsVal (s q)) (hc : s c = [])
    {R : List Bool} (hRl : R.length = m + 1) (hRv : bitsVal R < bitsVal (s q)) (j : ℕ) :
    ∃ R' : List Bool, R'.length = m + 1 ∧
      bitsVal R' = (2 * bitsVal R + (hd ((s b).drop j)).toNat * bitsVal (s a)) % bitsVal (s q) ∧
      roundStep n (hornerBody r a b q c) (hornerStore s r b n R j) =
        hornerStore s r b n R' (j + 1) := by
  set B := s b with hB
  set D := B.drop j with hD
  have hDt : D.tail = B.drop (j + 1) := by rw [hD, List.tail_drop]
  have hRlt : bitsVal R < 2 ^ m := lt_trans hRv hq
  obtain ⟨hR1l, hR1v⟩ := bitsVal_shift hRl hRlt
  set R1 := (R ++ [false]).tail with hR1
  set t0 : Store k := Function.update (Function.update (Function.update s r R) b D) n
    (B.drop (j + 1)) with ht0
  have htail : tailAt n (hornerStore s r b n R j) = t0 := by
    simp only [tailAt, hornerStore, Function.update_self, Function.update_idem, ← hB, ← hD, hDt, ht0]
  rw [roundStep, htail]
  have ht0r : t0 r = R := by simp [ht0, hrb, hrn]
  simp only [hornerBody, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply, ht0r,
    Function.update_self, Function.update_idem, ← hR1]
  set A := bitsVal (s a) with hA
  set Q := bitsVal (s q) with hQ
  -- `r := 2 r mod q`
  have hX1q : Function.update t0 r R1 q = s q := by
    simp [ht0, hrq.symm, hbq.symm, hqn]
  obtain ⟨R2, hR2l, hR2v, hcs1⟩ := run_condSub hrq hrc hqc (Function.update t0 r R1) (n := m)
    (by simp [hR1l]) (by rw [hX1q]; exact hlq) (by rw [hX1q]; exact hq)
    (by rw [hX1q]; simp only [Function.update_self, hR1v]; omega)
  rw [hcs1]
  simp only [Function.update_self, hX1q] at hR2v
  set X2 := Function.update (Function.update (Function.update t0 r R1) c []) r R2 with hX2
  have hX2b : X2 b = D := by simp [hX2, ht0, hrb.symm, hbc, hbn]
  have hX2a : X2 a = s a := by simp [hX2, ht0, hra.symm, hab, hac, han]
  have hX2r : X2 r = R2 := by simp [hX2]
  have hR2lt : bitsVal R2 < Q := by rw [hR2v]; exact Nat.mod_lt _ (by omega)
  -- `r := r + a` on the bit `1`
  obtain ⟨R3, hR3l, hR3v, hif⟩ : ∃ R3 : List Bool, R3.length = m + 1 ∧
      bitsVal R3 = bitsVal R2 + (hd D).toNat * A ∧
      run (ifBit b (add r a) (prim (.carry keepOp r a))) X2 = Function.update X2 r R3 := by
    rw [run_ifBit, hX2b]
    by_cases hbit : hd D = true
    · simp only [hbit, ↓reduceIte]
      refine ⟨(carryOp addBit R2 (s a)).2, by simp [hR2l], ?_, ?_⟩
      · rw [bitsVal_carryOp_add (by rw [hR2l, hla]) (by rw [hR2l, pow_succ]; omega)]
        simp [hA]
      · simp only [run_prim, Prim.apply, hX2r, hX2a]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨R2, hR2l, by simp_all, ?_⟩
      simp only [run_prim, Prim.apply, hX2r, carryOp_keepOp]
  rw [hif]
  -- drop the bit, `r := r mod q`
  set X4 := Function.update (Function.update X2 r R3) b ((Function.update X2 r R3) b).tail with hX4
  have hX4q : X4 q = s q := by
    simp [hX4, hX2, ht0, Function.update_apply, hrq.symm, hbq.symm, hqn, hqc]
  have hR3lt : bitsVal R3 < 2 * Q := by
    rw [hR3v]; cases hd D <;> simp <;> omega
  obtain ⟨R4, hR4l, hR4v, hcs2⟩ := run_condSub hrq hrc hqc X4 (n := m)
    (by simp [hX4, hrb, hR3l]) (by rw [hX4q]; exact hlq) (by rw [hX4q]; exact hq)
    (by rw [hX4q]; simpa [hX4, hrb] using hR3lt)
  refine ⟨R4, hR4l, ?_, ?_⟩
  · rw [hR4v, hX4q]
    simp only [hX4, Function.update_self, Function.update_of_ne hrb, hR3v, hR2v, hR1v]
    exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
  · rw [hcs2]
    funext i
    simp only [hX4, hX2, ht0, hornerStore, Function.update_apply]
    simp only [hrb.symm, hbc, hbn, ↓reduceIte, hDt, ← hB]
    split_ifs <;> simp_all

/-- **Modular multiplication.** On padded words `a`, `q` of `m + 1` bits with `q < 2^m` and
`a < q`, and an unpadded word `b`, with blank `c` and `n`: the tape `r` ends with a word of
`m + 1` bits and value `a b mod q`, the tape `b` ends blank, every other tape is unchanged. -/
theorem run_mulModB {r a b q c n : Fin k} (hra : r ≠ a) (hrb : r ≠ b) (hrq : r ≠ q)
    (hrc : r ≠ c) (hrn : r ≠ n) (hab : a ≠ b) (hac : a ≠ c) (han : a ≠ n) (hbq : b ≠ q)
    (hbc : b ≠ c) (hbn : b ≠ n) (hqc : q ≠ c) (hqn : q ≠ n) (hcn : c ≠ n)
    (s : Store k) {m : ℕ} (hla : (s a).length = m + 1) (hlq : (s q).length = m + 1)
    (hq : bitsVal (s q) < 2 ^ m) (ha : bitsVal (s a) < bitsVal (s q)) (hc : s c = [])
    (hn : s n = []) :
    ∃ R : List Bool, R.length = m + 1 ∧
      bitsVal R = bitsVal (s a) * bitsVal (s b) % bitsVal (s q) ∧
      run (mulModB r a b q c n) s = Function.update (Function.update s r R) b [] := by
  set Z := (carryOp subBit (s a) (s a)).2 with hZ
  have hZl : Z.length = m + 1 := by simp [hZ, hla]
  have hZv : bitsVal Z = 0 := by rw [hZ, bitsVal_carryOp_sub_of_le rfl le_rfl, Nat.sub_self]
  have h₁ : run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s)) =
      hornerStore s r b n Z 0 := by
    simp only [run_prim, Prim.apply, Function.update_self, Function.update_of_ne hra.symm,
      Function.update_idem, ← hZ, hornerStore, List.drop_zero]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have hiter : ∀ j ≤ (s b).length, ∃ R : List Bool, R.length = m + 1 ∧
      bitsVal R = bitsVal (s a) * bitsVal ((s b).take j) % bitsVal (s q) ∧
      (roundStep n (hornerBody r a b q c))^[j] (hornerStore s r b n Z 0) =
        hornerStore s r b n R j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Z, hZl, by simp [hZv], rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨R, hRl, hRv, hR⟩ := ih (by omega)
      have hRq : bitsVal R < bitsVal (s q) := by rw [hRv]; exact Nat.mod_lt _ (by omega)
      obtain ⟨R', hR'l, hR'v, hR'⟩ := roundStep_hornerStore hra hrb hrq hrc hrn hab hac han hbq
        hbc hbn hqc hqn hcn s hla hlq hq ha hc hRl hRq j
      refine ⟨R', hR'l, ?_, ?_⟩
      · rw [hR'v, hRv, bitsVal_take_succ (by omega), horner_step]
      · rw [Function.iterate_succ_apply', hR, hR']
  obtain ⟨R, hRl, hRv, hR⟩ := hiter (s b).length le_rfl
  refine ⟨R, hRl, by rw [hRv, List.take_length], ?_⟩
  rw [mulModB, run_seq, run_seq, run_seq, h₁, run_loop_roundStep]
  have hn' : hornerStore s r b n Z 0 n = s b := by simp [hornerStore]
  rw [hn', hR, hornerStore, List.drop_length]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-! ### Times of the blocks -/

theorem lenBound_addModB (x y q c : Fin k) (L : ℕ) : lenBound (addModB x y q c) L = L := by
  simp [addModB, condSub, lenBound, Prim.grow]

theorem lenBound_subModB (x y q c : Fin k) (L : ℕ) : lenBound (subModB x y q c) L = L := by
  simp [subModB, condSub, lenBound, Prim.grow]

theorem timeBound_addModB (x y q c : Fin k) (L : ℕ) :
    timeBound (addModB x y q c) L = 12 * L + 19 := by
  simp [addModB, condSub, timeBound, lenBound, Prim.grow, Prim.pad]; ring

theorem timeBound_subModB (x y q c : Fin k) (L : ℕ) :
    timeBound (subModB x y q c) L = 14 * L + 22 := by
  simp [subModB, condSub, timeBound, lenBound, Prim.grow, Prim.pad]; ring

theorem lenBound_hornerBody (r a b q c : Fin k) : lenBound (hornerBody r a b q c) = (· + 1) := by
  funext L
  simp [hornerBody, seqs, condSub, lenBound, Prim.grow]

theorem timeBound_hornerBody (r a b q c : Fin k) (L : ℕ) :
    timeBound (hornerBody r a b q c) L = 28 * L + 73 := by
  simp [hornerBody, seqs, condSub, timeBound, lenBound, Prim.grow, Prim.pad]; ring

theorem iterate_add_one (L : ℕ) : ∀ j, (· + 1)^[j] L = L + j
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iterate_add_one L j]; rfl

theorem iterMax_add_one (L : ℕ) : iterMax (· + 1) L = 2 * L := by
  refine le_antisymm (Finset.sup_le fun j hj => ?_) ?_
  · rw [iterate_add_one]; simp at hj; omega
  · have := le_iterMax (· + 1) (L := L) (j := L) le_rfl
    rw [iterate_add_one] at this; omega

theorem lenBound_mulModB (r a b q c n : Fin k) (L : ℕ) : lenBound (mulModB r a b q c n) L = 2 * L := by
  simp only [mulModB, lenBound, Prim.grow, add_zero, lenBound_hornerBody, iterMax_add_one]

theorem timeBound_mulModB_le (r a b q c n : Fin k) (L : ℕ) :
    timeBound (mulModB r a b q c n) L ≤ 80 * (L + 1) ^ 2 := by
  simp only [mulModB, timeBound, lenBound, Prim.grow, Prim.pad, add_zero, timeBound_hornerBody,
    lenBound_hornerBody, iterate_add_one, roundTime]
  have hsup : (Finset.range L).sup (fun j => 2 * (L + j) + 3 + (28 * (L + j) + 73)) ≤
      60 * L + 76 := Finset.sup_le fun j hj => by simp at hj; omega
  nlinarith

/-- **Horner's rule sweeps `a` in each of its `|b|` rounds.** -/
theorem le_exactTime_mulModB {r a b q c n : Fin k} (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (han : a ≠ n) (s : Store k) :
    (s b).length * (2 * (s a).length + 4) ≤ exactTime (mulModB r a b q c n) s := by
  set s' := run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s)) with hs'
  have hn : s' n = s b := by simp [hs', run_prim, Prim.apply, hrb.symm]
  have ha : s' a = s a := by simp [hs', run_prim, Prim.apply, hra.symm, han]
  have h := le_exactTime_loop n a (hornerBody r a b q c) rfl han
    (preserves_hornerBody hra.symm hab hac) s'
  rw [hn, ha] at h
  refine h.trans ?_
  simp only [mulModB, exactTime_seq, ← hs']
  omega

end Prog

end SigabaNeo.Tape
