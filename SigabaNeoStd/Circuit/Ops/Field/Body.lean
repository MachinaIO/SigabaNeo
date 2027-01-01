import SigabaNeoStd.Circuit.Ops.Field.Spec
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond
import SigabaNeoStd.Machines.ComponentMachine.Words.F1

/-!
# The round of the `Field` machine

The machine of `Field⟨L, Wl, n, j, M, x⟩` runs on `34` tapes:

| tape | content | tape | content |
| --- | --- | --- | --- |
| `0`–`5` | `L Wl n j M x` (`2` `3`: countdowns `N`, `J`) | `6` | the word `w` (popped) |
| `7` | countdown `LC` of `l` | `8` | loop counter |
| `9` | the popped bit | `10` `11` | `0`, `1` of width `Wl` |
| `12` `13` | `0`, `1` of width `|j|` | `14` `15` | `0`, `1` of width `|n|` |
| `16` | the field length `KC` | `17` | the field register `Y` |
| `18` | the thermometer `Q` | `19`–`24` | flags `E D O UJ UN TL` |
| `25`–`27` | scratch flags | `28` | `1^M` |
| `29`–`31` | scratch of `unaryB` | `32` | a copy of `w` |
| `33` | the flag `x = 1` | | |

One round (`body`) reads one bit of `w` and runs one step of the streaming decoder
(`FieldSpec.pstep`) while the position is before the cut `l` (`E` is the passed cut). It is a
straight line of primitives and of bit branches between programs of the same skeleton, so its
time depends only on the word lengths. `run_body` is its action on the abstract state `MS`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words

namespace FieldTM

abbrev P (p : Prim 34) : Prog 34 := .prim p

/-- `i := s i`, a branch twin. -/
abbrev keep (i j : Fin 34) : Prog 34 := P (.carry keepOp i j)

/-- One round. -/
def body : Prog 34 :=
  seqs (P (.pop 6 9))
    [P (.eq 7 10 25), P (.carry orOp 19 25), P (.carry subBit 7 11),
     P (.eq 3 12 25), P (.carry andNotOp 25 22),
     P (.copy 26 20), P (.carry andNotOp 26 19), P (.carry andOp 26 25),
     P (.copy 27 20), P (.carry orOp 27 19), P (.copy 25 27),
     P (.carry norOp 27 9), P (.carry notAndOp 25 9),
     P (.carry andOp 20 19), P (.carry orOp 20 25),
     P (.carry orOp 21 25), P (.carry andNotOp 21 27),
     condCarry 26 24 18 orNotOp keepOp,
     condPush 26 17 9,
     condCarry 26 18 18 (sinOp false) keepOp,
     condCarry 26 16 11 addBit keepOp,
     condDec 27 3 12 25 22 13,
     condDec 27 2 14 25 23 15,
     P (.clear 9), P (.clear 25), P (.clear 26), P (.clear 27)]

/-- The words that stay fixed through the rounds. -/
structure Cs where
  p0 : List Bool
  p1 : List Bool
  p4 : List Bool
  p5 : List Bool
  zw : List Bool
  ow : List Bool
  zj : List Bool
  oj : List Bool
  zn : List Bool
  on : List Bool
  u : List Bool
  wc : List Bool
  x1 : Bool

/-- The words that change. -/
structure MS where
  w : List Bool
  lc : List Bool
  j : List Bool
  n : List Bool
  kc : List Bool
  y : List Bool
  q : List Bool
  e : Bool
  d : Bool
  o : Bool
  uj : Bool
  un : Bool
  tl : Bool

/-- The words of a state, with `cw` on the loop counter. -/
def Gl (c : Cs) (m : MS) (cw : List Bool) : List (List Bool) :=
  [c.p0, c.p1, m.n, m.j, c.p4, c.p5, m.w, m.lc, cw, [], c.zw, c.ow, c.zj, c.oj, c.zn, c.on,
    m.kc, m.y, m.q, [m.e], [m.d], [m.o], [m.uj], [m.un], [m.tl], [], [], [], c.u, [], [], [], c.wc,
    [c.x1]]

/-- The store of a state (the loop counter blank). -/
def G (c : Cs) (m : MS) : Tape.Store 34 := ofList (Gl c m [])

/-- One round on the state. -/
def mstep (c : Cs) (m : MS) : MS :=
  let b := hd m.w
  let e' := m.e || decide (m.lc = c.zw)
  let tgt := decide (m.j = c.zj) && !m.uj
  let g := m.d && !e' && tgt
  let de := m.d || e'
  let cl := !de && !b
  let op := !de && b
  { w := m.w.tail
    lc := (carryOp subBit m.lc c.ow).2
    e := e'
    d := (m.d && e') || op
    o := (m.o || op) && !cl
    tl := if g then m.tl || !(m.q.headD false) else m.tl
    y := if g then (m.y ++ [b]).tail else m.y
    q := if g then (m.q ++ [false]).tail else m.q
    kc := if g then (carryOp addBit m.kc c.ow).2 else m.kc
    uj := if cl then m.uj || decide (m.j = c.zj) else m.uj
    j := if cl then (carryOp subBit m.j c.oj).2 else m.j
    un := if cl then m.un || decide (m.n = c.zn) else m.un
    n := if cl then (carryOp subBit m.n c.on).2 else m.n }

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by cases l <;> rfl
theorem headD_take_one (l : List Bool) : (l.take 1).headD false = hd l := by cases l <;> rfl

theorem update_G (c : Cs) (m : MS) (cw : List Bool) :
    Function.update (G c m) 8 cw = ofList (Gl c m cw) := by
  rw [G, update_ofList _ _ _ (by simp [Gl])]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_body (c : Cs) (m : MS) (cw : List Bool) :
    run body (Function.update (G c m) 8 cw) = Function.update (G c (mstep c m)) 8 cw := by
  rw [update_G, update_G]
  simp only [body, seqs, run_seq, run_prim, Prim.apply, run_condCarry, run_condPush,
    run_condDec (k := 34) 27 3 12 25 22 13 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    run_condDec (k := 34) 27 2 14 25 23 15 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
    update_ofList, List.length_cons, List.length_nil, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT]
  congr 1
  simp only [mstep, List.cons.injEq, carryOp_one, carryOp_keepOp, carryOp_sinOp_snd, hd_take_one,
    headD_take_one, orOp, andOp, andNotOp, notAndOp, norOp, orNotOp, hd_cons, List.headD_cons]
  simp only [keepOp, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all

end FieldTM

end SigabaNeo.Circuit.Ops
