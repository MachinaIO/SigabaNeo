import PE.ExpLUT.Impl.Parse.DimsLog
import PE.ExpLUT.Impl.Parse.Dims

/-!
# The dimension block of the `ParseInst` machine

`dimsP : Prog 16` computes, from the binary parameter words `S`, `k`, `Kp`
(`Component.bitsBE (Nat.size x) x`), the unary words `1^N`, `1^K`, `1^R`, `1^(mb + K)`, `1^(2 b)` and
`1^Kp` of the dimensions (`ExpLUTParse.Dims`). Tapes:

* `0`, `1`, `2`: the parameter words of `S`, `k`, `Kp` (unchanged);
* `3`: `1^N`; `4`: `1^K`; `5`: `1^R`; `6`: `1^(mb + K)`; `7`: `1^(2 b)`; `8`: `1^Kp` (outputs,
  blank at the start);
* `9`, `10`: loop counters; `11`: the scratch copy of `unaryB`;
* `12`: `1^b` (`b = addrF S`); `13`: `1^unit`; `14`, `15`: scratch words.

The scratch tapes `9 … 15` are blank at the start and at the end. The phases:

* `phA`: `1^b` on tape `12`, from `b = 8 + |t| + [bitsVal t ≠ 0]` for the word `true :: t` of `S`
  (`addrF_cons`), `b = 0` for `S = 0`;
* `phB`: `1^(2 b)`; `1^N` by doubling once per bit of `1^(b + 1 + 2 |k| + ⌈log₂ (|k|+1)⌉)` (`|k| = ⌈log₂ (k+1)⌉`);
* `phC`: `1^unit`, the product of `1^(b + 16)` and `1^(k + 1)`;
* `phD`: `1^K`, the product of `2 unit` and `4 (b + 16 + 4 |k|)`;
* `phE`: `1^(mb + K)`; `phF`: `1^R`, `1^Kp`, cleanup.

Every tape of the block holds a word computed from the parameter words only, so with all its tapes
public its time depends on the parameters only (`obp_dimsP`, `P = Finset.univ`).
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.Circuit

namespace DimsTM

/-! ### The program -/

/-- `1^b` on tape `12`. -/
def phA : Prog 16 := .ifBlank 0 (nop 9) (seqs (.prim (.copy 14 0)) [.prim (.tail 14),
  unaryB 14 11 9 15 10, repP (.prim (.snoc 12 true)) 7, addU 14 12 9,
  .ifBlank 15 (nop 9) (.prim (.snoc 12 true)), .prim (.clear 14), .prim (.clear 15)])

/-- `1^(2 b)` on tape `7`, `1^N` on tape `3`. -/
def phB : Prog 16 := .seq LengthBits.count <| seqs (addU 12 7 9) [addU 12 7 9, addU 12 14 9, .prim (.snoc 14 true),
  repP (addU 1 14 9) 1, powU 14 3 9 10, .prim (.clear 14)]

/-- `1^unit` on tape `13`. -/
def phC : Prog 16 := seqs (unaryB 1 11 9 14 10) [.prim (.snoc 14 true), addU 12 15 9,
  repP (.prim (.snoc 15 true)) 15, mulU 15 14 13 9 10, .prim (.clear 14), .prim (.clear 15)]

/-- `1^K` on tape `4`. -/
def phD : Prog 16 := seqs (addU 12 15 9) [repP (.prim (.snoc 15 true)) 15,
  repP (addU 1 15 9) 3, repP (addU 13 14 9) 1, repP (mulU 14 15 4 9 10) 3,
  .prim (.clear 14), .prim (.clear 15)]

/-- `1^(mb + K)` on tape `6`. -/
def phE : Prog 16 := seqs (repP (mulU 3 4 6 9 10) 2) [repP (addU 13 6 9) 407, addU 4 6 9]

/-- `1^R` on tape `5`, `1^Kp` on tape `8`, cleanup. -/
def phF : Prog 16 := seqs (addU 6 5 9) [.prim (.snoc 5 true), repP (mulU 4 7 5 9 10) 1,
  unaryB 2 11 9 8 10, .prim (.clear 12), .prim (.clear 13)]

/-- **The dimension block.** -/
def dimsP : Prog 16 := seqs phA [phB, phC, phD, phE, phF]

theorem wf_dimsP : dimsP.WF := by
  simp only [dimsP, phA, phB, phC, phD, phE, phF, seqs, Prog.WF, nop, true_and, and_true]
  and_intros
  all_goals first
    | trivial
    | exact LengthBits.wf
    | exact wf_unaryB (by decide) (by decide) (by decide) (by decide)
    | exact wf_addU (by decide)
    | exact wf_mulU (by decide) (by decide) (by decide)
    | exact wf_powU (by decide) (by decide) (by decide)
    | exact wf_repP trivial _
    | (refine wf_repP (wf_addU ?_) _; decide)
    | (refine wf_repP (wf_mulU ?_ ?_ ?_) _ <;> decide)
    | decide
    | simp [Prog.Preserves, Prim.writes]

theorem coinFree_dimsP : dimsP.CoinFree := by
  have h1 := coinFree_repP (p := (.prim (.snoc 12 true) : Prog 16)) rfl 7
  have h2 := coinFree_repP (p := addU (1 : Fin 16) 14 9) rfl 1
  have h3 := coinFree_repP (p := (.prim (.snoc 15 true) : Prog 16)) rfl 15
  have h4 := coinFree_repP (p := addU (13 : Fin 16) 14 9) rfl 1
  have h5 := coinFree_repP (p := mulU (3 : Fin 16) 4 6 9 10) rfl 2
  have h6 := coinFree_repP (p := addU (13 : Fin 16) 6 9) rfl 407
  have h7 := coinFree_repP (p := mulU (4 : Fin 16) 7 5 9 10) rfl 1
  have h8 := coinFree_repP (p := addU (1 : Fin 16) 15 9) rfl 3
  have h9 := coinFree_repP (p := mulU (14 : Fin 16) 15 4 9 10) rfl 3
  simp only [CoinFree] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [CoinFree, dimsP, phA, phB, phC, phD, phE, phF, seqs, coinFreeB, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, Bool.and_true]
  rfl

/-- Normalize the store after the blocks of the program. -/
macro "runSimp" : tactic => `(tactic| simp [base, run_ifBlank, update_ofList16, run_prim,
    Prim.apply, run_repP_snoc,
    run_unaryB (k := 16) (src := 14) (rem := 11) (cnt := 9) (dst := 15) (tmp := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_unaryB (k := 16) (src := 1) (rem := 11) (cnt := 9) (dst := 14) (tmp := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_unaryB (k := 16) (src := 2) (rem := 11) (cnt := 9) (dst := 8) (tmp := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_addU' (k := 16) (a := 14) (d := 12) (c := 9) (by decide) (by decide),
    run_addU' (k := 16) (a := 12) (d := 7) (c := 9) (by decide) (by decide),
    run_addU' (k := 16) (a := 12) (d := 14) (c := 9) (by decide) (by decide),
    run_addU' (k := 16) (a := 4) (d := 6) (c := 9) (by decide) (by decide),
    run_addU' (k := 16) (a := 6) (d := 5) (c := 9) (by decide) (by decide),
    run_addU' (k := 16) (a := 12) (d := 15) (c := 9) (by decide) (by decide),
    run_repP_addU (k := 16) (a := 1) (d := 15) (c := 9) (by decide) (by decide) (by decide),
    run_repP_addU (k := 16) (a := 1) (d := 14) (c := 9) (by decide) (by decide) (by decide),
    run_repP_addU (k := 16) (a := 13) (d := 14) (c := 9) (by decide) (by decide) (by decide),
    run_repP_addU (k := 16) (a := 13) (d := 6) (c := 9) (by decide) (by decide) (by decide),
    run_powU (k := 16) (e := 14) (d := 3) (c := 9) (t := 10) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_mulU' (k := 16) (a := 15) (b := 14) (d := 13) (c := 9) (t := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_repP_mulU (k := 16) (a := 14) (b := 15) (d := 4) (c := 9) (t := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_repP_mulU (k := 16) (a := 3) (b := 4) (d := 6) (c := 9) (t := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    run_repP_mulU (k := 16) (a := 4) (b := 7) (d := 5) (c := 9) (t := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])

/-! ### Correctness -/

theorem run_phA_nil (kw Kpw : List Bool) :
    run phA (base [] kw Kpw [] [] [] [] [] [] [] []) = base [] kw Kpw [] [] [] [] [] [] [] [] := by
  simp [phA, base, run_ifBlank]

theorem run_phA_cons (t kw Kpw : List Bool) :
    run phA (base (true :: t) kw Kpw [] [] [] [] [] [] [] []) =
      base (true :: t) kw Kpw [] [] [] [] [] []
        (r (8 + t.length + if bitsVal t = 0 then 0 else 1)) [] := by
  simp only [phA, seqs]
  runSimp
  split_ifs <;> simp [update_ofList16, run_prim, Prim.apply, List.replicate_add,
    List.replicate_succ']

theorem run_phB (Sw kw Kpw : List Bool) (a : ℕ) :
    run phB (base Sw kw Kpw [] [] [] [] [] [] (r a) []) =
      base Sw kw Kpw (r (2 ^ (a + 1 + 2 * kw.length + LengthBits.bits kw.length))) [] [] [] (r (a * 2)) [] (r a) [] := by
  simp only [phB, seqs, run_seq, LengthBits.run_count, LengthBits.result]
  runSimp
  rw [show LengthBits.bits kw.length + a + (2 * kw.length + 1) = a + 1 + 2 * kw.length + LengthBits.bits kw.length by omega, show a + a = a * 2 by omega]

theorem run_phC (Sw kw Kpw oN o2b : List Bool) (a : ℕ) :
    run phC (base Sw kw Kpw oN [] [] [] o2b [] (r a) []) =
      base Sw kw Kpw oN [] [] [] o2b [] (r a) (r ((a + 16) * (bitsVal kw + 1))) := by
  simp only [phC, seqs]
  runSimp

theorem run_phD (Sw kw Kpw oN o2b : List Bool) (a u : ℕ) :
    run phD (base Sw kw Kpw oN [] [] [] o2b [] (r a) (r u)) =
      base Sw kw Kpw oN (r (4 * (2 * u * (a + 16 + 4 * kw.length)))) [] [] o2b [] (r a) (r u) := by
  rw [show a + 16 + 4 * kw.length = a + (4 * kw.length + 16) by omega]
  simp only [phD, seqs]
  runSimp

theorem run_phE (Sw kw Kpw o2b A : List Bool) (N K u : ℕ) :
    run phE (base Sw kw Kpw (r N) (r K) [] [] o2b [] A (r u)) =
      base Sw kw Kpw (r N) (r K) [] (r (3 * (N * K) + 408 * u + K)) o2b [] A (r u) := by
  simp only [phE, seqs]
  runSimp

theorem run_phF (Sw kw Kpw oN A U : List Bool) (K m b2 : ℕ) :
    run phF (base Sw kw Kpw oN (r K) [] (r m) (r b2) [] A U) =
      base Sw kw Kpw oN (r K) (r (m + 1 + K * b2 + K * b2)) (r m) (r b2) (r (bitsVal Kpw))
        [] [] := by
  simp only [phF, seqs]
  runSimp
  have : r (m + 1 + K * b2 + K * b2) =
      List.replicate m true ++ true :: List.replicate (2 * (K * b2)) true := by
    rw [show m + 1 + K * b2 + K * b2 = m + (2 * (K * b2) + 1) by ring, r, List.replicate_add,
      List.replicate_succ]
  rw [this]

/-! ### Length bounds -/

theorem maxLe_seq_iff {M : ℕ} {p q : Prog 16} {s : St} :
    MaxLe M (.seq p q) s ↔ MaxLe M p s ∧ MaxLe M q (run p s) := Iff.rfl

theorem maxLe_ifBlank_iff {M : ℕ} {i : Fin 16} {p q : Prog 16} {s : St} :
    MaxLe M (.ifBlank i p q) s ↔ if s i = [] then MaxLe M p s else MaxLe M q s := Iff.rfl

theorem maxLe_prim_iff {M : ℕ} {p : Prim 16} {s : St} : MaxLe M (.prim p) s ↔ maxLen s ≤ M :=
  Iff.rfl

/-- A bound on the longest word of a store. -/
macro "mlen" : tactic => `(tactic| first
  | (refine (maxLe_prim_iff).2 (maxLen_ofList16_le ?_); simp; omega)
  | (refine maxLen_ofList16_le ?_; simp; omega))

/-- The length bound of one block. -/
macro "blk" : tactic => `(tactic| first
  | mlen
  | exact maxLe_addU (by decide) (by decide) _ (by mlen) (by simp; omega)
  | exact maxLe_repP_addU (by decide) (by decide) (by decide) _ (by simp) _ (by mlen) (by simp; omega)
  | exact maxLe_repP_snoc _ _ (by mlen) (by simp; omega)
  | exact maxLe_mulU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by mlen) (by simp; omega)
  | exact maxLe_repP_mulU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) _ (by mlen)
      (by simp; omega)
  | exact maxLe_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) (by simp)
      (by simp) (by mlen) (by simp; omega)
  | exact maxLe_powU (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) (by mlen) (by simp; omega))

/-- Split the length bounds of a sequence of blocks. -/
macro "blks" : tactic => `(tactic| repeat' (first | blk | refine ⟨?_, ?_⟩))

theorem maxLe_phB (Sw kw Kpw : List Bool) (a : ℕ) {M : ℕ} (h0 : Sw.length ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : a * 2 ≤ M) (h4 : a + 1 + 2 * kw.length + LengthBits.bits kw.length ≤ M)
    (h5 : 2 ^ (a + 1 + 2 * kw.length + LengthBits.bits kw.length) ≤ M) :
    MaxLe M phB (base Sw kw Kpw [] [] [] [] [] [] (r a) []) := by
  have h5' : 2 ^ (LengthBits.bits kw.length + a + (2 * kw.length + 1)) ≤ M := by
    rwa [show LengthBits.bits kw.length + a + (2 * kw.length + 1) = a + 1 + 2 * kw.length + LengthBits.bits kw.length by omega]
  have hb : 2 ^ LengthBits.bits kw.length ≤ M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : LengthBits.bits kw.length ≤
      a + 1 + 2 * kw.length + LengthBits.bits kw.length)).trans h5
  rw [phB, maxLe_seq_iff, LengthBits.run_count]
  refine ⟨LengthBits.maxLe_count _ _ _ _ h0 h1 h2 (by simp; omega) hb, ?_⟩
  simp only [LengthBits.result, seqs, maxLe_seq_iff]
  runSimp
  blks

theorem maxLe_phA_nil (kw Kpw : List Bool) {M : ℕ} (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) :
    MaxLe M phA (base [] kw Kpw [] [] [] [] [] [] [] []) := by
  simp only [phA, maxLe_ifBlank_iff]
  simp only [base, ofList_apply]
  simp only [List.getD_cons_zero, if_true, nop]
  mlen

theorem maxLe_phA_cons (t kw Kpw : List Bool) {M : ℕ} (h0 : t.length + 1 ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : 8 + t.length + 1 ≤ M)
    (h4 : bitsVal t ≤ M) :
    MaxLe M phA (base (true :: t) kw Kpw [] [] [] [] [] [] [] []) := by
  simp only [phA, maxLe_ifBlank_iff]
  simp only [base, ofList_apply]
  simp only [seqs, maxLe_seq_iff, maxLe_ifBlank_iff]
  runSimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try split_ifs
  all_goals try runSimp
  all_goals blks

theorem maxLe_phC (Sw kw Kpw oN o2b : List Bool) (a : ℕ) {M : ℕ} (h0 : Sw.length ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : oN.length ≤ M) (h4 : o2b.length ≤ M)
    (h5 : bitsVal kw + 1 ≤ M) (h6 : a + 16 ≤ M) (h7 : (a + 16) * (bitsVal kw + 1) ≤ M) :
    MaxLe M phC (base Sw kw Kpw oN [] [] [] o2b [] (r a) []) := by
  simp only [phC, seqs, maxLe_seq_iff]
  runSimp
  blks

theorem maxLe_phD (Sw kw Kpw oN o2b : List Bool) (a u : ℕ) {M : ℕ} (h0 : Sw.length ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : oN.length ≤ M) (h4 : o2b.length ≤ M)
    (h5 : a + 16 + 4 * kw.length ≤ M) (h6 : 2 * u ≤ M) (h7 : 4 * (2 * u * (a + 16 + 4 * kw.length)) ≤ M) :
    MaxLe M phD (base Sw kw Kpw oN [] [] [] o2b [] (r a) (r u)) := by
  rw [show a + 16 + 4 * kw.length = a + (4 * kw.length + 16) by omega] at h7
  simp only [phD, seqs, maxLe_seq_iff]
  runSimp
  -- Normalize the sixteen successor steps before using the product bound.
  simp only [Nat.add_assoc, Nat.reduceAdd]
  blks

theorem maxLe_phE (Sw kw Kpw o2b A : List Bool) (N K u : ℕ) {M : ℕ} (h0 : Sw.length ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : N ≤ M) (h4 : o2b.length ≤ M)
    (h5 : A.length ≤ M) (h6 : K ≤ M) (h7 : u ≤ M) (h8 : 3 * (N * K) + 408 * u + K ≤ M) :
    MaxLe M phE (base Sw kw Kpw (r N) (r K) [] [] o2b [] A (r u)) := by
  simp only [phE, seqs, maxLe_seq_iff]
  runSimp
  blks

theorem maxLe_phF (Sw kw Kpw oN A U : List Bool) (K m b2 : ℕ) {M : ℕ} (h0 : Sw.length ≤ M)
    (h1 : kw.length ≤ M) (h2 : Kpw.length ≤ M) (h3 : oN.length ≤ M) (h4 : A.length ≤ M)
    (h5 : U.length ≤ M) (h6 : K ≤ M) (h7 : b2 ≤ M) (h8 : m + 1 + K * b2 + K * b2 ≤ M)
    (h9 : bitsVal Kpw ≤ M) :
    MaxLe M phF (base Sw kw Kpw oN (r K) [] (r m) (r b2) [] A U) := by
  simp only [phF, seqs, maxLe_seq_iff]
  runSimp
  blks

/-! ### Charged time -/

theorem cnt_ifBlank_eq (M : ℕ) (i : Fin 16) (p q : Prog 16) (s : St) :
    cnt M (.ifBlank i p q) s = 1 + if s i = [] then cnt M p s else cnt M q s := rfl

theorem cnt_ifBlank_le (M : ℕ) (i : Fin 16) (p q : Prog 16) (s : St) :
    cnt M (.ifBlank i p q) s ≤ 1 + (cnt M p s + cnt M q s) := by
  rw [cnt_ifBlank_eq]; split_ifs <;> omega

/-- A bound on the charged time of one block. -/
macro "cb1" : tactic => `(tactic| first
  | with_reducible exact (cnt_prim _ _ _).le
  | with_reducible exact le_refl (cnt _ LengthBits.count _)
  | with_reducible exact cnt_addU_le (by decide) (by decide) _ _
  | with_reducible exact cnt_repP_addU_le (by decide) (by decide) (by decide) _ (by simp) _ _
  | with_reducible exact (cnt_repP_snoc _ _ _).le
  | with_reducible exact cnt_mulU_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) _
  | with_reducible exact cnt_repP_mulU_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) _ _
  | with_reducible exact cnt_unaryB_le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) (by simp) (by simp) _
  | with_reducible exact cnt_powU_le (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp) (by simp) _)

/-- Bound the charged time of a sequence of blocks by the sum of the block bounds. -/
macro "cbs" : tactic => `(tactic| repeat' (first
  | with_reducible apply Nat.add_le_add
  | cb1
  | apply le_trans (cnt_ifBlank_le _ _ _ _ _)
  | exact le_rfl))

theorem cnt_phB (Sw kw Kpw : List Bool) (a : ℕ) {M Q : ℕ} (h1 : a + 1 + 2 * kw.length + LengthBits.bits kw.length ≤ Q)
    (h2 : 2 ^ (a + 1 + 2 * kw.length + LengthBits.bits kw.length) ≤ Q) :
    cnt M phB (base Sw kw Kpw [] [] [] [] [] [] (r a) []) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  rw [show a + 1 + 2 * kw.length + LengthBits.bits kw.length = LengthBits.bits kw.length + a + (2 * kw.length + 1) by omega] at h1 h2
  have hc := LengthBits.cnt_count Sw kw Kpw (r a) M
  have hx : (kw.length + 1) * 2 ^ LengthBits.bits kw.length ≤ Q := by
    calc _ ≤ 2 ^ kw.length * 2 ^ LengthBits.bits kw.length :=
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self
         _ ≤ _ := by
            rw [← pow_add]
            exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
              kw.length + LengthBits.bits kw.length ≤
                LengthBits.bits kw.length + a + (2 * kw.length + 1))).trans h2
  have hx' := Nat.mul_le_mul_left (100 * (M + 1)) hx
  rw [← mul_assoc] at hx'
  have hc' := hc.trans hx'
  unfold base at hc'
  simp only [phB, seqs, cnt_seq, LengthBits.run_count, LengthBits.result]
  runSimp
  apply Nat.le_trans
  · cbs
  simp only [Prim.pad]
  simp
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  nlinarith

theorem cnt_phA_nil (kw Kpw : List Bool) (M : ℕ) :
    cnt M phA (base [] kw Kpw [] [] [] [] [] [] [] []) ≤ 4 * (M + 1) := by
  rw [phA, cnt_ifBlank_eq, if_pos (by rfl)]
  simp only [nop, cnt_prim, Prim.pad]
  omega

theorem cnt_phA_cons (t kw Kpw : List Bool) {M Q : ℕ} (h1 : t.length ≤ Q) (h2 : bitsVal t ≤ Q) :
    cnt M phA (base (true :: t) kw Kpw [] [] [] [] [] [] [] []) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  simp only [phA, cnt_ifBlank_eq]
  simp only [base, ofList_apply]
  simp only [seqs, cnt_seq, nop]
  runSimp
  apply Nat.le_trans
  · cbs
  simp [Prim.pad]
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  nlinarith

theorem cnt_phC (Sw kw Kpw oN o2b : List Bool) (a : ℕ) {M Q : ℕ} (h1 : kw.length ≤ Q)
    (h2 : bitsVal kw + 1 ≤ Q) (h3 : a + 16 ≤ Q) (h4 : (a + 16) * (bitsVal kw + 1) ≤ Q) :
    cnt M phC (base Sw kw Kpw oN [] [] [] o2b [] (r a) []) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  simp only [phC, seqs, cnt_seq]
  runSimp
  apply Nat.le_trans
  · cbs
  simp [Prim.pad]
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  have := Nat.mul_le_mul_left (M + 1) h3
  have := Nat.mul_le_mul_left (M + 1) h4
  nlinarith

theorem cnt_phD (Sw kw Kpw oN o2b : List Bool) (a u : ℕ) {M Q : ℕ} (h1 : 2 * u ≤ Q)
    (h2 : 4 * (2 * u * (a + 16 + 4 * kw.length)) ≤ Q) (h3 : a + 16 + 4 * kw.length ≤ Q) :
    cnt M phD (base Sw kw Kpw oN [] [] [] o2b [] (r a) (r u)) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  simp only [phD, seqs, cnt_seq]
  runSimp
  apply Nat.le_trans
  · cbs
  simp [Prim.pad]
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  have := Nat.mul_le_mul_left (M + 1) h3
  nlinarith

theorem cnt_phE (Sw kw Kpw o2b A : List Bool) (N K u : ℕ) {M Q : ℕ} (h1 : N ≤ Q) (h2 : K ≤ Q)
    (h3 : 408 * u ≤ Q) (h4 : N * K ≤ Q) :
    cnt M phE (base Sw kw Kpw (r N) (r K) [] [] o2b [] A (r u)) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  simp only [phE, seqs, cnt_seq]
  runSimp
  apply Nat.le_trans
  · cbs
  simp [Prim.pad]
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  have := Nat.mul_le_mul_left (M + 1) h3
  have := Nat.mul_le_mul_left (M + 1) h4
  nlinarith

theorem cnt_phF (Sw kw Kpw oN A U : List Bool) (K m b2 : ℕ) {M Q : ℕ} (h1 : m ≤ Q) (h2 : K ≤ Q)
    (h3 : K * b2 ≤ Q) (h4 : Kpw.length ≤ Q) (h5 : bitsVal Kpw ≤ Q) :
    cnt M phF (base Sw kw Kpw oN (r K) [] (r m) (r b2) [] A U) ≤ 5000 * ((M + 1) * (Q + 1)) := by
  simp only [phF, seqs, cnt_seq]
  runSimp
  apply Nat.le_trans
  · cbs
  simp [Prim.pad]
  have := Nat.mul_le_mul_left (M + 1) h1
  have := Nat.mul_le_mul_left (M + 1) h2
  have := Nat.mul_le_mul_left (M + 1) h3
  have := Nat.mul_le_mul_left (M + 1) h4
  have := Nat.mul_le_mul_left (M + 1) h5
  nlinarith

/-! ### The block on the parameter words -/

/-- The parameter word of `x`. -/
abbrev pw (x : ℕ) : List Bool := Component.bitsBE (Nat.size x) x

theorem ofList_params (Sw kw Kpw : List Bool) :
    (ofList [Sw, kw, Kpw] : St) = base Sw kw Kpw [] [] [] [] [] [] [] [] := by
  funext t; fin_cases t <;> rfl

theorem base_final (Sw kw Kpw oN oK oR oMK o2b oKp : List Bool) :
    base Sw kw Kpw oN oK oR oMK o2b oKp [] [] = ofList [Sw, kw, Kpw, oN, oK, oR, oMK, o2b, oKp] := by
  funext t; fin_cases t <;> rfl

/-- The shape of the word of `S`, and the facts the bounds need. -/
theorem pw_cases (S : ℕ) :
    (pw S = [] ∧ addrF S = 0) ∨ ∃ t, pw S = true :: t ∧
      addrF S = 8 + t.length + (if bitsVal t = 0 then 0 else 1) ∧ t.length + 1 ≤ S ∧
      bitsVal t ≤ S := by
  rcases bitsBE_size_shape S with ⟨rfl, h⟩ | ⟨_, t, h⟩
  · exact Or.inl ⟨h, addrF_zero⟩
  · right
    have hv := bitsVal_bitsBE_size S
    rw [h] at hv
    have hS := bitsVal_true_cons t
    have h2 : t.length < 2 ^ t.length := Nat.lt_two_pow_self
    refine ⟨t, h, by rw [← hv, addrF_cons], by omega, by omega⟩

theorem run_phA_pw (S : ℕ) (kw Kpw : List Bool) :
    run phA (base (pw S) kw Kpw [] [] [] [] [] [] [] []) =
      base (pw S) kw Kpw [] [] [] [] [] [] (r (addrF S)) [] := by
  rcases pw_cases S with ⟨h, ha⟩ | ⟨t, h, ha, -, -⟩
  · rw [h, run_phA_nil, ha]; rfl
  · rw [h, run_phA_cons, ha]

theorem length_pw (x : ℕ) : (pw x).length = Nat.size x := Component.length_bitsBE _ _

theorem eF_pw (S k : ℕ) : addrF S + 1 + 2 * (pw k).length + LengthBits.bits (pw k).length = eF S k := by
  simp only [length_pw, eF, LengthBits.bits, clog_succ_eq_size]

theorem logUnitF_pw (S k : ℕ) : addrF S + 16 + 4 * (pw k).length = logUnitF S k := by
  rw [length_pw, logUnitF, clog_succ_eq_size]

theorem unitF_pw (S k : ℕ) : (addrF S + 16) * (bitsVal (pw k) + 1) = unitF S k := by
  rw [bitsVal_bitsBE_size, unitF]

/-- **The dimensions in unary.** -/
theorem run_dimsP (S k Kp : ℕ) :
    run dimsP (ofList [pw S, pw k, pw Kp] : St) =
      ofList [pw S, pw k, pw Kp, r (NF S k), r (KF S k), r (RF S k), r (mbF S k + KF S k),
        r (addrF S * 2), r Kp] := by
  obtain ⟨-, -, -, -, -, -, -, hK, -⟩ := dim_bounds S k
  rw [ofList_params]
  simp only [dimsP, seqs, run_seq]
  rw [run_phA_pw, run_phB, eF_pw, run_phC, unitF_pw, run_phD, logUnitF_pw, ← hK, run_phE, run_phF,
    bitsVal_bitsBE_size, base_final]
  congr 5
  all_goals (unfold mbF; ring)

/-- **No word is ever longer than `M`.** -/
theorem maxLe_dimsP (S k Kp : ℕ) {M : ℕ}
    (hM : RF S k + Kp + (pw S).length + (pw k).length + (pw Kp).length ≤ M) :
    MaxLe M dimsP (ofList [pw S, pw k, pw Kp] : St) := by
  obtain ⟨hN1, hNS, hNk, hNe, hu1, hu2, hKu, hK, hK1, hNK, hmb, hR, hb2⟩ := dim_bounds S k
  have hR' := hR
  unfold mbF at hR' hNK hmb
  have hsk := length_pw k
  have hsz := size_le_self k
  have hbk : bitsVal (pw k) = k := bitsVal_bitsBE_size k
  have hbKp : bitsVal (pw Kp) = Kp := bitsVal_bitsBE_size Kp
  have hsKp : (pw Kp).length = Kp.size := length_pw Kp
  have heF := eF_pw S k
  have huF := unitF_pw S k
  have hNF : NF S k = 2 ^ eF S k := rfl
  have hNK' : NF S k ≤ NF S k * KF S k := Nat.le_mul_of_pos_right _ hK1
  rw [ofList_params]
  simp only [dimsP, seqs, maxLe_seq_iff]
  rw [run_phA_pw, run_phB, eF_pw, ← hNF, run_phC, unitF_pw, run_phD, logUnitF_pw, ← hK, run_phE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases pw_cases S with ⟨h, ha⟩ | ⟨t, h, ha, ht1, ht2⟩
    · rw [h]; exact maxLe_phA_nil _ _ (by omega) (by omega)
    · rw [h]
      have : t.length + 1 = (pw S).length := by rw [h]; rfl
      refine maxLe_phA_cons _ _ _ (by omega) (by omega) (by omega) ?_ (by omega)
      split_ifs at ha <;> omega
  · refine maxLe_phB _ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [heF]; omega
    · rw [heF, ← hNF]; omega
  · refine maxLe_phC _ _ _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)
      (by omega) (by omega) (by rw [huF]; omega)
  · refine maxLe_phD _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by rw [logUnitF_pw]; have := logUnitF_le_KF S k; omega) (by omega)
      (by rw [logUnitF_pw, ← hK]; omega)
  · refine maxLe_phE _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by simp; omega) (by simp; omega) (by omega) (by omega) (by omega)
  · refine maxLe_phF _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by omega) (by omega) (by omega) (by rw [hbKp]; omega)

/-- **The charged time.** -/
theorem cnt_dimsP (S k Kp M : ℕ) :
    cnt M dimsP (ofList [pw S, pw k, pw Kp] : St) ≤
      30000 * ((M + 1) * (RF S k + Kp + 1)) := by
  obtain ⟨hN1, hNS, hNk, hNe, hu1, hu2, hKu, hK, hK1, hNK, hmb, hR, hb2⟩ := dim_bounds S k
  set Q := RF S k + Kp with hQ
  have hR' := hR
  unfold mbF at hR' hNK hmb
  have hsk := length_pw k
  have hsz := size_le_self k
  have hbk : bitsVal (pw k) = k := bitsVal_bitsBE_size k
  have hbKp : bitsVal (pw Kp) = Kp := bitsVal_bitsBE_size Kp
  have hsKp : (pw Kp).length = Kp.size := length_pw Kp
  have hKps := size_le_self Kp
  have heF := eF_pw S k
  have huF := unitF_pw S k
  have hNF : NF S k = 2 ^ eF S k := rfl
  have hNK' : NF S k ≤ NF S k * KF S k := Nat.le_mul_of_pos_right _ hK1
  have hT : M + 1 ≤ (M + 1) * (Q + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [ofList_params]
  simp only [dimsP, seqs, cnt_seq, run_seq]
  rw [run_phA_pw, run_phB, eF_pw, ← hNF, run_phC, unitF_pw, run_phD, logUnitF_pw, ← hK, run_phE]
  have hA : cnt M phA (base (pw S) (pw k) (pw Kp) [] [] [] [] [] [] [] []) ≤
      5000 * ((M + 1) * (Q + 1)) := by
    rcases pw_cases S with ⟨h, ha⟩ | ⟨t, h, ha, ht1, ht2⟩
    · rw [h]; have := cnt_phA_nil (pw k) (pw Kp) M; omega
    · rw [h]; exact cnt_phA_cons _ _ _ (by omega) (by omega)
  have hB := cnt_phB (pw S) (pw k) (pw Kp) (addrF S) (M := M) (Q := Q)
    (by rw [heF]; omega) (by rw [heF, ← hNF]; omega)
  have hC := cnt_phC (pw S) (pw k) (pw Kp) (r (NF S k)) (r (addrF S * 2)) (addrF S) (M := M)
    (Q := Q) (by omega) (by omega) (by omega) (by rw [huF]; omega)
  have hD := cnt_phD (pw S) (pw k) (pw Kp) (r (NF S k)) (r (addrF S * 2)) (addrF S)
    (unitF S k) (M := M) (Q := Q) (by omega) (by rw [logUnitF_pw, ← hK]; omega)
    (by rw [logUnitF_pw]; have := logUnitF_le_KF S k; omega)
  have hE := cnt_phE (pw S) (pw k) (pw Kp) (r (addrF S * 2)) (r (addrF S)) (NF S k) (KF S k)
    (unitF S k) (M := M) (Q := Q) (by omega) (by omega) (by omega) (by omega)
  have hF := cnt_phF (pw S) (pw k) (pw Kp) (r (NF S k)) (r (addrF S)) (r (unitF S k)) (KF S k)
    (3 * (NF S k * KF S k) + 408 * unitF S k + KF S k) (addrF S * 2) (M := M) (Q := Q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- With all tapes public, the block's time depends only on the parameter words. -/
theorem obp_univ : ∀ (p : Prog 16), p.CoinFree → ObP Finset.univ p
  | .prim p, _ => .prim' (by cases p <;> simp [primAgree])
  | .coin _, h => absurd h (by simp [CoinFree, coinFreeB])
  | .seq p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .seq (obp_univ p h.1) (obp_univ q h.2)
  | .ifBlank i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBlank i (obp_univ p h.1) (obp_univ q h.2)
  | .ifBit i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBitP i (Finset.mem_univ i) (obp_univ p h.1) (obp_univ q h.2)
  | .loop i body, h => .loop i (obp_univ body h)

theorem obp_dimsP : ObP Finset.univ dimsP := obp_univ _ coinFree_dimsP

end DimsTM

end SigabaNeo.ComponentMachines.ExpLUTParse
