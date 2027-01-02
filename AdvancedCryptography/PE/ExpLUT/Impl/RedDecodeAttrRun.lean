import PE.ExpLUT.Impl.RedDecodeAttrProg

/-!
# The rounds of the `DecodeAttr` machine

For the bits `Q` of `q` and the cut `ql`, the word is `w = Q.take ql`. After `t` positions the
state holds (`PInv`): the bits not yet read, the cut countdown, the flag `ql < t` and the flag
`t ≤ |w|`. A position before `|w|` shifts its bit into `Bt` (`pstep_bt`). After `i` rounds
(`BInv`), `Bt` is zero and `Y` holds `8 (k - i)` zeros followed by the bytes `0, …, i - 1` of the
word (`enc`). `run_main`: the loop of `k` rounds.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.CoinBlocks (slice)

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift
open AdvancedCryptography.ExpLUT.Arch

namespace DecodeAttrTM

/-- The constants of width `W`. -/
structure CsOk (c : Cs) (W : ℕ) : Prop where
  z0 : c.z0 = List.replicate W false
  o1 : c.o1 = (List.replicate W false ++ [true]).tail

/-- The state after `t` positions. -/
structure PInv (W ql : ℕ) (Q : List Bool) (t : ℕ) (m : MS) : Prop where
  qs : m.qs = Q.drop t
  lcl : m.lc.length = W
  lcv : (bitsVal m.lc + t) % 2 ^ W = ql
  e : m.e = decide (ql < t)
  a : m.a = decide (t ≤ min ql Q.length)

section

variable {c : Cs} {W ql : ℕ} {Q : List Bool} {t : ℕ} {m : MS}

theorem take_one_drop_eq_nil (Q : List Bool) (t : ℕ) :
    decide ((Q.drop t).take 1 = []) = decide (Q.length ≤ t) := by
  simp [List.take_eq_nil_iff]

theorem eflag (hc : CsOk c W) (hl : ql < 2 ^ W) (h : PInv W ql Q t m) :
    (m.e || decide (m.lc = c.z0)) = decide (ql < t + 1) := by
  rw [h.e, hc.z0]; exact (countdown_zero h.lcl hl h.lcv).1

theorem vflag (hc : CsOk c W) (hl : ql < 2 ^ W) (h : PInv W ql Q t m) :
    (!(m.e || decide (m.lc = c.z0)) && !decide (m.qs.take 1 = [])) =
      decide (t < min ql Q.length) := by
  rw [eflag hc hl h, h.qs, take_one_drop_eq_nil, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem pstep_inv (hc : CsOk c W) (hl : ql < 2 ^ W) (h : PInv W ql Q t m) :
    PInv W ql Q (t + 1) (pstep c m) where
  qs := by simp [pstep, h.qs, List.tail_drop]
  lcl := by simp [pstep, h.lcl]
  lcv := by simp only [pstep]; rw [hc.o1]; exact countdown_dec h.lcl h.lcv
  e := eflag hc hl h
  a := by
    simp only [pstep]
    rw [vflag hc hl h, h.a, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem hd_take_one_drop (Q : List Bool) (t : ℕ) : hd ((Q.drop t).take 1) = Q.getD t false := by
  rcases h : Q.drop t with _ | ⟨b, r⟩
  · rw [List.drop_eq_nil_iff] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  · have : Q[t]? = some b := by
      rw [← List.head?_drop, h]; rfl
    simp [List.getD_eq_getElem?_getD, this]

theorem pstep_bt (hc : CsOk c W) (hl : ql < 2 ^ W) (h : PInv W ql Q t m) :
    (pstep c m).bt =
      if t < min ql Q.length then (m.bt ++ [Q.getD t false]).tail else m.bt := by
  simp only [pstep]
  rw [vflag hc hl h, h.qs, hd_take_one_drop]
  simp

end

/-- The word. -/
def wd (ql : ℕ) (Q : List Bool) : List Bool := Q.take ql

theorem length_wd (ql : ℕ) (Q : List Bool) : (wd ql Q).length = min ql Q.length := by
  simp [wd]

/-- The bits of the byte `i` read after `j` positions. -/
def tk (ql : ℕ) (Q : List Bool) (i j : ℕ) : List Bool := ((wd ql Q).drop (8 * i)).take j

theorem tk_succ (ql : ℕ) (Q : List Bool) (i j : ℕ) :
    tk ql Q i (j + 1) =
      if 8 * i + j < min ql Q.length then tk ql Q i j ++ [Q.getD (8 * i + j) false]
      else tk ql Q i j := by
  unfold tk
  rw [List.take_add_one]
  split_ifs with h
  · congr 1
    rw [List.getElem?_drop, wd, List.getElem?_take]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 * i + j < Q.length by omega)]
  · rw [List.getElem?_drop, List.getElem?_eq_none (by rw [length_wd]; omega)]
    simp

theorem length_tk (ql : ℕ) (Q : List Bool) (i j : ℕ) :
    (tk ql Q i j).length = min j (min ql Q.length - 8 * i) := by
  simp [tk, length_wd]

/-- **Eight positions** from the start of byte `i`: `Bt` holds the bits of the byte read as a
number. -/
theorem piter {c : Cs} {W ql : ℕ} {Q : List Bool} (hc : CsOk c W) (hl : ql < 2 ^ W) (i : ℕ)
    {m : MS} (h : PInv W ql Q (8 * i) m) (hbt : m.bt = List.replicate 8 false) :
    ∀ j ≤ 8, PInv W ql Q (8 * i + j) ((pstep c)^[j] m) ∧
      ((pstep c)^[j] m).bt = List.replicate (8 - (tk ql Q i j).length) false ++ tk ql Q i j ∧
      ((pstep c)^[j] m).y = m.y
  | 0, _ => ⟨h, by simp [hbt, tk], rfl⟩
  | j + 1, hj => by
    obtain ⟨h1, h2, h3⟩ := piter hc hl i h hbt j (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨pstep_inv hc hl h1, ?_, h3⟩
    rw [pstep_bt hc hl h1, h2, tk_succ]
    split_ifs with hlt
    · have hl' : (tk ql Q i j).length = j := by rw [length_tk]; omega
      rw [hl', List.length_append, hl', List.length_singleton,
        show 8 - j = (8 - (j + 1)) + 1 by omega, List.replicate_succ]
      simp
    · rfl

/-- The flush: `n` bits of `Bt` into `Y`. -/
theorem fiter (m : MS) : ∀ n ≤ m.bt.length,
    (fstep^[n] m).y = (m.y ++ m.bt.take n).drop n ∧
      (fstep^[n] m).bt = m.bt.drop n ++ List.replicate n false
  | 0, _ => by simp
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := fiter m n (by omega)
    rw [Function.iterate_succ_apply']
    have hb : hd (fstep^[n] m).bt = m.bt[n] := by
      rw [h2, List.drop_eq_getElem_cons (by omega)]; rfl
    refine ⟨?_, ?_⟩
    · simp only [fstep]
      rw [hb, h1, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        ← List.append_assoc, ← List.drop_append_of_le_length (by simp; omega), List.tail_drop]
    · simp only [fstep]
      rw [h2, List.drop_eq_getElem_cons (show n < m.bt.length by omega), List.cons_append,
        List.cons_append, List.tail_cons, List.replicate_succ', List.append_assoc]

/-- The encodings of the first `i` bytes. -/
def enc (ql : ℕ) (Q : List Bool) (i : ℕ) : List Bool :=
  (List.range i).flatMap fun j => Component.bitsBE 8 (ofBits (slice (wd ql Q) (8 * j) 8))

/-- The state after `i` rounds, for `k` rounds. -/
structure BInv (W ql : ℕ) (Q : List Bool) (k i : ℕ) (m : MS) : Prop where
  p : PInv W ql Q (8 * i) m
  bt : m.bt = List.replicate 8 false
  y : m.y = List.replicate (8 * (k - i)) false ++ enc ql Q i

theorem byte_eq (ql : ℕ) (Q : List Bool) (i : ℕ) :
    List.replicate (8 - (tk ql Q i 8).length) false ++ tk ql Q i 8 =
      Component.bitsBE 8 (ofBits (slice (wd ql Q) (8 * i) 8)) := by
  have hl : (tk ql Q i 8).length ≤ 8 := by rw [length_tk]; omega
  rw [Ops.ofBits_eq_bitsVal, show slice (wd ql Q) (8 * i) 8 = tk ql Q i 8 from rfl,
    bitsBE_bitsVal_le hl]

/-- **One round** keeps the invariant. -/
theorem bstep_inv {c : Cs} {W ql k : ℕ} {Q : List Bool} (hc : CsOk c W) (hl : ql < 2 ^ W)
    {i : ℕ} (hi : i < k) {m : MS} (h : BInv W ql Q k i m) :
    BInv W ql Q k (i + 1) (bstep c m) := by
  obtain ⟨p1, b1, y1⟩ := piter hc hl i h.p h.bt 8 le_rfl
  rw [byte_eq] at b1
  set m' := (pstep c)^[8] m
  have hbl : m'.bt.length = 8 := by rw [b1, Component.length_bitsBE]
  obtain ⟨f1, f2⟩ := fiter m' 8 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have : (fstep^[8] m').qs = m'.qs ∧ (fstep^[8] m').lc = m'.lc ∧ (fstep^[8] m').e = m'.e ∧
        (fstep^[8] m').a = m'.a := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by rw [bstep, this.1, p1.qs]; ring_nf, by rw [bstep, this.2.1, p1.lcl],
      by rw [bstep, this.2.1, show 8 * (i + 1) = 8 * i + 8 by ring]; exact p1.lcv,
      by rw [bstep, this.2.2.1, p1.e]; ring_nf, by rw [bstep, this.2.2.2, p1.a]; ring_nf⟩
  · rw [bstep, f2, List.drop_eq_nil_of_le (by omega)]; rfl
  · rw [bstep, f1, y1, h.y, List.take_of_length_le (by omega), b1,
      show 8 * (k - i) = 8 + 8 * (k - (i + 1)) by omega, List.replicate_add, List.append_assoc,
      List.append_assoc, List.drop_left' (by simp)]
    simp [enc, List.range_succ, List.flatMap_append]

/-- The rounds as a function of the round count. -/
def bstepN (c : Cs) : ℕ × MS → ℕ × MS := fun a => (a.1 + 1, bstep c a.2)

theorem bstepN_iter (c : Cs) (m : MS) : ∀ r, (bstepN c)^[r] (0, m) = (r, (bstep c)^[r] m)
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply', bstepN_iter c m r, Function.iterate_succ_apply']
    rfl

/-- **The rounds**: after `k` rounds the invariant holds at `k`. -/
theorem run_main {c : Cs} {W ql k : ℕ} {Q : List Bool} (hc : CsOk c W) (hl : ql < 2 ^ W)
    {m : MS} (h : BInv W ql Q k 0 m) (cw : List Bool) (hcw : cw.length = k) :
    run (.loop 18 body) (Function.update (G c m) 18 cw) = G c ((bstep c)^[k] m) ∧
      BInv W ql Q k k ((bstep c)^[k] m) := by
  have hI : ∀ a : ℕ × MS, (a.1 ≤ k → BInv W ql Q k a.1 a.2) →
      ((bstepN c a).1 ≤ k → BInv W ql Q k (bstepN c a).1 (bstepN c a).2) :=
    fun a ha hle => bstep_inv hc hl (by simp only [bstepN] at hle; omega)
      (ha (by simp only [bstepN] at hle; omega))
  have hrun := run_loop_iter (σ := ℕ × MS) 18 body (fun a => G c a.2) (bstepN c)
    (fun a => a.1 ≤ k → BInv W ql Q k a.1 a.2)
    (fun a w _ => run_body c a.2 w) hI cw (0, m) (fun _ => h)
  have hit : ∀ r, ((bstepN c)^[r] (0, m)).1 ≤ k →
      BInv W ql Q k ((bstepN c)^[r] (0, m)).1 ((bstepN c)^[r] (0, m)).2 := by
    intro r
    induction r with
    | zero => exact fun _ => h
    | succ r ih => rw [Function.iterate_succ_apply']; exact hI _ ih
  have h2 := hit cw.length
  rw [bstepN_iter] at hrun h2
  rw [hcw] at hrun h2
  refine ⟨?_, h2 le_rfl⟩
  rw [hrun, update_G]
  rfl

/-- **The verdict** at position `8 k`. -/
theorem okF_eq {c : Cs} {W ql k : ℕ} {Q : List Bool} (hc : CsOk c W) (hl : ql < 2 ^ W) {m : MS}
    (h : BInv W ql Q k k m) : okF c m = decide ((wd ql Q).length = 8 * k) := by
  unfold okF
  rw [vflag hc hl h.p, h.p.a, length_wd, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end DecodeAttrTM

end AdvancedCryptography.ExpLUT.Red
