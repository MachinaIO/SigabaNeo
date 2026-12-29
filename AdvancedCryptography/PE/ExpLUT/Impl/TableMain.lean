import PE.ExpLUT.Impl.TableProg

/-!
# The blocks of the main phase of the `TableParse` machine

The stores of the main phase are `G c m`: the words fixed through the main phase (`Cs`: the
parameters, the input words, the templates) and the words that change (`MS`). Each block of
`TableProg` acts on `G c m` as a function of `m` (`run_rd`, `run_bitBody`, ...).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

/-- The words fixed through the main phase. -/
structure Cs where
  p0 : List Bool
  p1 : List Bool
  p2 : List Bool
  p3 : List Bool
  p4 : List Bool
  w : List Bool
  l : List Bool
  uA1 : List Bool
  uA : List Bool
  zA : List Bool
  oneA : List Bool
  sq : List Bool
  uC : List Bool
  uPC : List Bool
  u2b : List Bool
  ut : List Bool
  zb : List Bool
  ub : List Bool
  zw : List Bool
  ow : List Bool

/-- The words that change. -/
structure MS where
  wc : List Bool
  lc : List Bool
  e : Bool
  sh : Bool
  bad : Bool
  x1 : Bool
  x : List Bool
  g1 : List Bool
  g2 : List Bool
  tab : List Bool
  R : List Bool
  cur : List Bool
  v : List Bool
  pw : List Bool
  r : List Bool
  cv : List Bool
  E : List Bool
  sc : List Bool
  c1 : List Bool
  c2 : List Bool
  c3 : List Bool
  c4 : List Bool
  mode : List Bool

/-- The words of a store of the main phase. -/
def Gl (c : Cs) (m : MS) : List (List Bool) :=
  [c.p0, c.p1, c.p2, c.p3, c.p4, c.w, c.l, c.uA1, c.uA, c.zA, c.oneA, c.sq, c.uC, c.uPC, c.u2b,
    c.ut, c.zb, c.ub, [], [], [], [], m.wc, m.lc, c.zw, c.ow, [m.e], [m.sh], [m.bad], [m.x1], m.x,
    m.g1, m.g2, m.tab, m.R, m.cur, m.v, m.pw, m.r, m.cv, m.E, m.sc, m.c1, m.c2, m.c3, m.c4, [],
    m.mode]

/-- A store of the main phase. -/
def G (c : Cs) (m : MS) : Tape.Store 48 := ofList (Gl c m)

theorem G_apply (c : Cs) (m : MS) (i : Fin 48) : G c m i = (Gl c m).getD i.val [] := rfl

/-! ### Reading a bit -/

/-- The position test: past the cut (`e`, or the countdown at zero). -/
def ge (c : Cs) (m : MS) : Bool := decide (m.lc = c.zw) || m.e

/-- One read. -/
def rdS (c : Cs) (m : MS) : MS :=
  { m with
    wc := m.wc.tail
    lc := (carryOp subBit m.lc c.ow).2
    e := ge c m
    sh := m.sh || (decide (m.wc.take 1 = []) || ge c m)
    x1 := hd (m.wc.take 1) && !ge c m }

theorem hd_carryOp_andNot (x : List Bool) (g : Bool) (hx : x.length ≤ 1) :
    hd (carryOp andNotOp x [g]).2 = (hd x && !g) := by
  rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩
  · rfl
  · rfl
  · simp at hx

set_option maxHeartbeats 2000000 in
theorem run_rd (c : Cs) (m : MS) (hx : m.x = []) (hg1 : m.g1 = []) (hg2 : m.g2 = []) :
    run rd (G c m) = G c (rdS c m) := by
  have h1 : (m.wc.take 1).length ≤ 1 := by simp
  simp only [rd, G, seqs, run_seq, run_prim, Prim.apply, run_push, Gl, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT, hx, hg1, hg2]
  simp only [rdS, ge, carryOp_one, orOp, List.headD_cons, hd_carryOp_andNot _ _ h1, hd_cons,
    List.singleton_append, List.tail_cons]
  rw [hx, hg1, hg2]

/-! ### The other blocks -/

/-- The simp set evaluating straight blocks on `G c m`. -/
macro "gsimp" : tactic => `(tactic| simp only [G, seqs, run_seq, run_prim, Prim.apply, run_push,
    run_sin, run_condCarry, run_copy, run_clear, run_tail, run_pop, run_nop, Gl, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT])

/-- One bit of a block. -/
def bitS (c : Cs) (m : MS) : MS :=
  { rdS c m with
    v := if (rdS c m).x1 then (carryOp addBit m.v m.pw).2 else m.v
    pw := (m.pw ++ [false]).tail }

theorem run_bitBody (c : Cs) (m : MS) (hx : m.x = []) (hg1 : m.g1 = []) (hg2 : m.g2 = []) :
    run bitBody (G c m) = G c (bitS c m) := by
  rw [bitBody, seqs, run_seq, run_rd c m hx hg1 hg2]
  gsimp
  simp only [carryOp_sinOp_snd, carryOp_keepOp]
  rfl

/-- The conditional subtraction on words. -/
def condSubF (r q : List Bool) : List Bool :=
  if hd (carryOp subBit r q).2 = true then r else (carryOp subBit r q).2

theorem run_condSub_G (c : Cs) (m : MS) (hsc : m.sc = []) (hl : m.r.length = c.sq.length) :
    run (condSub 38 11 41) (G c m) = G c { m with r := condSubF m.r c.sq } := by
  simp only [condSub, sub]
  gsimp
  simp only [run_ifBit, run_prim, Prim.apply]
  have hd' : ((carryOp subBit m.r c.sq).2).length = m.r.length := by simp
  split_ifs with h
  · simp only [ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h
    gsimp
    rw [carryOp_takeOp' _ _ hd', condSubF, hsc]
    simp only [h, ite_true]
  · simp only [ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h
    gsimp
    rw [carryOp_keepOp, condSubF, hsc]
    simp only [h, Bool.false_eq_true, ite_false]

/-- One round of the long division. -/
def divS (c : Cs) (m : MS) : MS :=
  { m with r := condSubF (m.r ++ [hd m.cv]).tail c.sq, cv := m.cv.tail }

theorem run_divBody (c : Cs) (m : MS) (hsc : m.sc = []) (hl : m.r.length = c.sq.length) :
    run (seqs (push 38 39) [tl 39, condSub 38 11 41]) (G c m) = G c (divS c m) := by
  simp only [seqs, run_seq]
  have e1 : run (push 38 39) (G c m) = G c { m with r := (m.r ++ [hd m.cv]).tail } := by
    gsimp
  have e2 : run (tl 39) (G c { m with r := (m.r ++ [hd m.cv]).tail }) =
      G c { m with r := (m.r ++ [hd m.cv]).tail, cv := m.cv.tail } := by
    gsimp
  rw [e1, e2, run_condSub_G c { m with r := (m.r ++ [hd m.cv]).tail, cv := m.cv.tail } hsc
    (by simp [hl])]
  rfl

/-- `bad := bad ∨ (r ≠ v)`. -/
theorem run_checkV (c : Cs) (m : MS) (hg1 : m.g1 = []) :
    run checkV (G c m) = G c { m with bad := m.bad || !decide (m.r = m.v) } := by
  simp only [checkV]
  gsimp
  simp only [carryOp_one, orNotOp, List.headD_cons]
  rw [hg1]

/-- The entry into `R`. -/
theorem run_storeR (c : Cs) (m : MS) (hc4 : m.c4 = []) :
    run (moveBits 34 38 45) (G c m) = G c { m with R := (m.R ++ m.r).drop m.r.length, r := [] } := by
  rw [run_moveBits _ _ _ (by decide) (by decide) (by decide)]
  simp only [G]
  rw [update_ofList _ _ _ (by simp [Gl]), update_ofList _ _ _ (by simp [Gl]),
    update_ofList _ _ _ (by simp [Gl])]
  simp only [Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.coe_ofNat_eq_mod, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, hc4]

/-- The entry into `tab`. -/
theorem run_storeTab (c : Cs) (m : MS) (hc4 : m.c4 = []) :
    run (moveBits 33 40 45) (G c m) =
      G c { m with tab := (m.tab ++ m.E).drop m.E.length, E := [] } := by
  rw [run_moveBits _ _ _ (by decide) (by decide) (by decide)]
  simp only [G]
  rw [update_ofList _ _ _ (by simp [Gl]), update_ofList _ _ _ (by simp [Gl]),
    update_ofList _ _ _ (by simp [Gl])]
  simp only [Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue,
    Fin.coe_ofNat_eq_mod, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, hc4]

/-- One round of `chunk reg`. -/
theorem run_chunk38Body (c : Cs) (m : MS) (hx : m.x = []) :
    run (seqs (pp 35 30) [push 38 30, clr 30]) (G c m) =
      G c { m with cur := m.cur.tail, r := (m.r ++ [hd m.cur]).tail } := by
  gsimp
  simp only [hd_take_one]
  rw [hx]

theorem run_chunk40Body (c : Cs) (m : MS) (hx : m.x = []) :
    run (seqs (pp 35 30) [push 40 30, clr 30]) (G c m) =
      G c { m with cur := m.cur.tail, E := (m.E ++ [hd m.cur]).tail } := by
  gsimp
  simp only [hd_take_one]
  rw [hx]

/-- The cyclic refill of the cursor. -/
theorem run_refill (c : Cs) (m : MS) :
    run (.ifBlank 35 (cp 35 34) (nop 35)) (G c m) =
      G c { m with cur := if m.cur = [] then m.R else m.cur } := by
  rw [run_ifBlank]
  by_cases h : m.cur = []
  · simp only [G_apply, Gl, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      List.getD_cons_succ, List.getD_cons_zero, h, ite_true]
    gsimp
  · simp only [G_apply, Gl, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      List.getD_cons_succ, List.getD_cons_zero, h, ite_false]
    gsimp

end TableTM

end AdvancedCryptography.ExpLUT.Arch
