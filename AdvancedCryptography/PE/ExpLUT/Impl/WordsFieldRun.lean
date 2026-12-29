import PE.ExpLUT.Impl.WordsFieldInv
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# The program of the `Field` machine and its run

`prog` sets up the constants, the flags and the copies (`pre`), writes `1^M` (`unaryB`), the
field register and the thermometer (`mid`), runs one round per bit of `w` (`loop 8 body`), folds
the verdict into tape `25` (`okP`), left-aligns the field (`loop 8 rot`), and writes the outputs
on the first tapes, the rest cleared (`outP`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords FieldSpec

namespace FieldTM

/-- The constants, the flags, the flag `x = 1` and the copies of `w`. -/
def pre : Prog 34 :=
  seqs (P (.copy 10 7))
    [P (.carry zeroOp 10 10), P (.copy 11 7), P (.carry oneOp 11 11),
     P (.copy 12 3), P (.carry zeroOp 12 12), P (.copy 13 3), P (.carry oneOp 13 13),
     P (.copy 14 2), P (.carry zeroOp 14 14), P (.copy 15 2), P (.carry oneOp 15 15),
     P (.copy 16 10), P (.eq 9 9 33),
     P (.eq 9 33 19), P (.eq 9 33 20), P (.eq 9 33 21), P (.eq 9 33 22), P (.eq 9 33 23),
     P (.eq 9 33 24), P (.eq 5 33 33), P (.copy 32 6), P (.copy 8 6)]

/-- `1^M` on tape `28`. -/
abbrev una : Prog 34 := unaryB 4 29 30 28 31

/-- The thermometer `1^M` and the field register `0^M`. -/
def mid : Prog 34 := seqs (P (.copy 18 28)) [P (.copy 17 28), P (.carry zeroOp 17 17)]

/-- The verdict on tape `25`, the counter `1^M` on tape `8`. -/
def okP : Prog 34 :=
  seqs (P (.copy 25 20))
    [P (.carry norOp 25 21), P (.eq 2 14 26), P (.carry andOp 25 26), P (.carry andNotOp 25 23),
     P (.carry andOp 25 22), P (.carry andNotOp 25 24), P (.copy 27 33), P (.carry andOp 27 18),
     P (.carry andNotOp 25 27), P (.clear 26), P (.clear 27), P (.copy 8 28)]

/-- One left shift of the field register and the thermometer while the thermometer starts
with `1`. -/
def rot : Prog 34 :=
  .ifBit 18 (.seq (P (.carry (sinOp false) 17 17)) (P (.carry (sinOp false) 18 18)))
    (.seq (keep 17 17) (keep 18 18))

/-- The outputs (zeroed unless the verdict holds) on tapes `0`–`2`, the rest cleared. -/
def outP : Prog 34 :=
  seqs (condCarry 25 17 17 keepOp zeroOp)
    [condCarry 25 16 16 keepOp zeroOp, P (.copy 0 17), P (.copy 1 16), P (.copy 2 25),
     P (.clear 3), P (.clear 4), P (.clear 5), P (.clear 6), P (.clear 7), P (.clear 8),
     P (.clear 9), P (.clear 10), P (.clear 11), P (.clear 12), P (.clear 13), P (.clear 14),
     P (.clear 15), P (.clear 16), P (.clear 17), P (.clear 18), P (.clear 19), P (.clear 20),
     P (.clear 21), P (.clear 22), P (.clear 23), P (.clear 24), P (.clear 25), P (.clear 26),
     P (.clear 27), P (.clear 28), P (.clear 29), P (.clear 30), P (.clear 31), P (.clear 32),
     P (.clear 33)]

/-- The part after `1^M`. -/
def rest : Prog 34 := seqs mid [.loop 8 body, okP, .loop 8 rot, outP]

/-- The program. -/
def prog : Prog 34 := seqs pre [una, rest]

/-- `0^|l|`. -/
abbrev R (l : List Bool) : List Bool := List.replicate l.length false

/-- `0^(|l|-1) 1`. -/
abbrev O (l : List Bool) : List Bool := (List.replicate l.length false ++ [true]).tail

/-- The initial words. -/
def l0 (a0 a1 a2 a3 a4 a5 W Lb : List Bool) : List (List Bool) :=
  [a0, a1, a2, a3, a4, a5, W, Lb, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], []]

/-- The words after `pre`. -/
def l1 (a0 a1 a2 a3 a4 a5 W Lb : List Bool) : List (List Bool) :=
  [a0, a1, a2, a3, a4, a5, W, Lb, W, [], R Lb, O Lb, R a3, O a3, R a2, O a2, R Lb, [], [],
    [false], [false], [false], [false], [false], [false], [], [], [], [], [], [], [], W,
    [decide (a5 = [true])]]

set_option maxHeartbeats 1000000 in
theorem run_pre (a0 a1 a2 a3 a4 a5 W Lb : List Bool) :
    run pre (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) = ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) := by
  simp only [pre, seqs, run_seq, run_prim, Prim.apply, l0, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  simp [l1, carryOp_zeroOp_snd, carryOp_oneOp_snd]

theorem run_una (l : List (List Bool)) (hl : l.length = 34) (h29 : l.getD 29 [] = [])
    (h30 : l.getD 30 [] = []) (h28 : l.getD 28 [] = []) (h31 : l.getD 31 [] = []) :
    run una (ofList l : Tape.Store 34) = ofList (l.set 28 (List.replicate (bitsVal (l.getD 4 [])) true)) := by
  rw [una, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ h29 h30 h28 h31, update_ofList _ _ _ (by
      simp [hl])]
  rfl

/-- The fixed words. -/
def c0 (a0 a1 a2 a3 a4 a5 W Lb : List Bool) : Cs :=
  ⟨a0, a1, a4, a5, R Lb, O Lb, R a3, O a3, R a2, O a2,
    List.replicate (bitsVal a4) true, W, decide (a5 = [true])⟩

/-- The state before the rounds. -/
def m0 (a2 a3 a4 W Lb : List Bool) : MS :=
  ⟨W, Lb, a3, a2, R Lb, List.replicate (bitsVal a4) false, List.replicate (bitsVal a4) true,
    false, false, false, false, false, false⟩

set_option maxHeartbeats 1000000 in
theorem run_setup (a0 a1 a2 a3 a4 a5 W Lb : List Bool) :
    run (seqs pre [una, mid]) (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) =
      Function.update (G (c0 a0 a1 a2 a3 a4 a5 W Lb) (m0 a2 a3 a4 W Lb)) 8 W := by
  simp only [seqs, run_seq, run_pre]
  rw [run_una _ rfl rfl rfl rfl rfl, update_G]
  simp only [mid, seqs, run_seq, run_prim, Prim.apply, l1, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  simp [Gl, c0, m0, carryOp_zeroOp_snd]

/-- The rounds as a function of the round count. -/
def mstepN (c : Cs) : ℕ × MS → ℕ × MS := fun a => (a.1 + 1, mstep c a.2)

theorem mstepN_iter (c : Cs) (m : MS) : ∀ r, (mstepN c)^[r] (0, m) = (r, (mstep c)^[r] m)
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply', mstepN_iter c m r, Function.iterate_succ_apply']
    rfl

/-- **The rounds**: after `|w₀|` rounds the invariant holds at `|w₀|`. -/
theorem run_main {Wl wj wn M l j n : ℕ} {w0 : List Bool} {c : Cs} {m : MS}
    (hc : CsOk c Wl wj wn) (hl : l < 2 ^ Wl) (hj : j < 2 ^ wj) (hn : n < 2 ^ wn)
    (h : Inv Wl wj wn M l j n w0 0 m) :
    run (.loop 8 body) (Function.update (G c m) 8 w0) = G c ((mstep c)^[w0.length] m) ∧
      Inv Wl wj wn M l j n w0 w0.length ((mstep c)^[w0.length] m) := by
  have hI : ∀ a : ℕ × MS, (a.1 ≤ w0.length → Inv Wl wj wn M l j n w0 a.1 a.2) →
      ((mstepN c a).1 ≤ w0.length → Inv Wl wj wn M l j n w0 (mstepN c a).1 (mstepN c a).2) :=
    fun a ha hle => inv_step hc hl hj hn (ha (by simp only [mstepN] at hle; omega))
      (by simp only [mstepN] at hle; omega)
  have hrun := run_loop_iter (σ := ℕ × MS) 8 body (fun a => G c a.2) (mstepN c)
    (fun a => a.1 ≤ w0.length → Inv Wl wj wn M l j n w0 a.1 a.2)
    (fun a w _ => run_body c a.2 w) hI w0 (0, m) (fun _ => h)
  have hit : ∀ r, ((mstepN c)^[r] (0, m)).1 ≤ w0.length →
      Inv Wl wj wn M l j n w0 ((mstepN c)^[r] (0, m)).1 ((mstepN c)^[r] (0, m)).2 := by
    intro r
    induction r with
    | zero => exact fun _ => h
    | succ r ih => rw [Function.iterate_succ_apply']; exact hI _ ih
  have h2 := hit w0.length
  rw [mstepN_iter] at hrun h2
  refine ⟨?_, h2 le_rfl⟩
  rw [hrun, update_G]
  rfl

/-- The verdict. -/
def okv (c : Cs) (m : MS) : Bool :=
  !m.d && !m.o && decide (m.n = c.zn) && !m.un && m.uj && !m.tl && !(c.x1 && m.q.headD false)

/-- The words after the verdict, with `y`, `q` on tapes `17`, `18` and `cw` on tape `8`. -/
def Hl (c : Cs) (m : MS) (b : Bool) (y q cw : List Bool) : List (List Bool) :=
  [c.p0, c.p1, m.n, m.j, c.p4, c.p5, m.w, m.lc, cw, [], c.zw, c.ow, c.zj, c.oj, c.zn, c.on,
    m.kc, y, q, [m.e], [m.d], [m.o], [m.uj], [m.un], [m.tl], [b], [], [], c.u, [], [], [], c.wc,
    [c.x1]]

set_option maxHeartbeats 1000000 in
theorem run_okP (c : Cs) (m : MS) :
    run okP (G c m) = ofList (Hl c m (okv c m) m.y m.q c.u) := by
  simp only [okP, G, seqs, run_seq, run_prim, Prim.apply, Gl, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  simp only [Hl, okv, carryOp_one, andOp, andNotOp, norOp, List.headD_cons]

/-- One shift step. -/
def rstep (a : List Bool × List Bool) : List Bool × List Bool :=
  if hd a.2 then ((a.1 ++ [false]).tail, (a.2 ++ [false]).tail) else a

set_option maxHeartbeats 1000000 in
theorem run_rot (c : Cs) (m : MS) (b : Bool) (y q cw : List Bool) :
    run rot (Function.update (ofList (Hl c m b y q []) : Tape.Store 34) 8 cw) =
      Function.update (ofList (Hl c m b (rstep (y, q)).1 (rstep (y, q)).2 [])) 8 cw := by
  rw [update_ofList _ _ _ (by simp [Hl]), update_ofList _ _ _ (by simp [Hl])]
  simp only [rot, run_ifBit, run_seq, run_prim, Prim.apply, Hl, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT, rstep]
  split_ifs <;> simp [carryOp_sinOp_snd, carryOp_keepOp]

theorem run_rotL (c : Cs) (m : MS) (b : Bool) (y q : List Bool) :
    run (.loop 8 rot) (ofList (Hl c m b y q c.u) : Tape.Store 34) =
      ofList (Hl c m b (rstep^[c.u.length] (y, q)).1 (rstep^[c.u.length] (y, q)).2 []) := by
  have h := run_loop_iter (σ := List Bool × List Bool) 8 rot
    (fun a => ofList (Hl c m b a.1 a.2 [])) rstep (fun _ => True)
    (fun a w _ => run_rot c m b a.1 a.2 w) (fun _ _ => trivial) c.u (y, q) trivial
  rw [update_ofList _ _ _ (by simp [Hl]), update_ofList _ _ _ (by simp [Hl])] at h
  exact h

/-- The output words. -/
def outL (b : Bool) (y k : List Bool) : List (List Bool) :=
  [if b then y else R y, if b then k else R k, [b], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

set_option maxHeartbeats 1000000 in
theorem run_outP (c : Cs) (m : MS) (b : Bool) (y q : List Bool) :
    run outP (ofList (Hl c m b y q []) : Tape.Store 34) = ofList (outL b y m.kc) := by
  simp only [outP, seqs, run_seq, run_prim, Prim.apply, run_condCarry, Hl, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT]
  cases b <;> simp [outL, carryOp_keepOp, carryOp_zeroOp_snd]

theorem rstep_iter (a b : ℕ) (g : List Bool) : ∀ i,
    rstep^[i] (List.replicate a false ++ g, List.replicate a true ++ List.replicate b false) =
      (List.replicate (a - i) false ++ g ++ List.replicate (min i a) false,
        List.replicate (a - i) true ++ List.replicate (b + min i a) false)
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', rstep_iter a b g i]
    by_cases h : i < a
    · obtain ⟨r, hr⟩ : ∃ r, a - i = r + 1 := ⟨a - i - 1, by omega⟩
      rw [hr, show a - (i + 1) = r by omega, show min (i + 1) a = min i a + 1 by omega]
      simp only [rstep, List.replicate_succ, List.append_assoc, List.cons_append, hd_cons,
        ite_true, List.tail_cons, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← List.replicate_succ', List.replicate_succ]
      · rw [← List.replicate_succ']; rfl
    · rw [show a - (i + 1) = 0 by omega, show a - i = 0 by omega,
        show min (i + 1) a = min i a by omega]
      simp only [List.replicate_zero, List.nil_append, rstep]
      cases b + min i a with
      | zero => rfl
      | succ r => rfl

theorem length_rstep_iter : ∀ (i : ℕ) (a : List Bool × List Bool),
    (rstep^[i] a).1.length = a.1.length
  | 0, _ => rfl
  | i + 1, a => by
    rw [Function.iterate_succ_apply', ← length_rstep_iter i a]
    unfold rstep
    split_ifs
    · cases h : (rstep^[i] a).1 <;> simp
    · rfl

/-- **The verdict** against the streaming decoder. -/
theorem okv_eq {Wl wj wn M l j n x : ℕ} {W : List Bool} {i : ℕ} {c : Cs} {m : MS}
    (hc : CsOk c Wl wj wn) (hn : n < 2 ^ wn) (h : Inv Wl wj wn M l j n W i m)
    (hx1 : c.x1 = decide (x = 1)) :
    okv c m = (!(pAt j l W i).d && !(pAt j l W i).o && decide ((pAt j l W i).t = n) &&
      decide (j < n) && lenOk M x (pAt j l W i).f) := by
  have hN := (countdown_zero h.nl hn h.nv).2
  rw [← h.un, ← hc.zn] at hN
  unfold okv
  rw [h.d, h.o, h.uj, h.tl, h.q, hx1, headD_q]
  generalize (pAt j l W i) = p at hN ⊢
  revert hN
  generalize decide (m.n = c.zn) = z
  generalize m.un = u
  cases z <;> cases u <;> cases p.d <;> cases p.o <;> simp [lenOk]
  all_goals first
    | (intro h1 h2; exact absurd h2 h1)
    | (intro ht; subst ht; by_cases hx : x = 1 <;> by_cases hjt : j < p.t <;> simp [hx, hjt] <;>
        by_cases h1 : M < p.f.length <;> by_cases h2 : p.f.length < M <;> simp [h1, h2] <;> omega)

end FieldTM

end AdvancedCryptography.ExpLUT.Arch
