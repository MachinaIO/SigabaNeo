import PE.ExpLUT.ReductionComponent
import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Shift.Basic

/-!
# The program of the `DecodeAttr` machine

The machine of `DecodeAttr⟨k, L, W⟩` runs on `24` tapes:

| tape | content | tape | content |
| --- | --- | --- | --- |
| `0`–`2` | `k L W` | `3` `4` | the inputs `q` (`L` bits), `ql` (`W` bits) |
| `5` | the bits of `q` (popped) | `6` | countdown `LC` of `ql` |
| `7` `8` | `0`, `1` of width `W` | `9` | the popped bit |
| `10` | always blank | `11` | scratch flag |
| `12` `13` | flags `E` (cut passed), `A` (all positions so far in the word) | `14` | flag `V` |
| `15` | the byte register `Bt` (`8` bits) | `16` | the output register `Y` (`8 k` bits) |
| `17` | `1^k` | `18` | loop counter |
| `19` | `k` in binary followed by `000` (`8 k`) | `20`–`22` | scratch of `unaryB` |
| `23` | `1^(8k)` | | |

One position (`posStep`) pops one bit of `q`, decides whether its position is in the word
`w = q.take ql` (before the cut and before the end of `q`), and if so shifts it into `Bt`. One
round of the loop (`body`) runs eight positions, then shifts the eight bits of `Bt` into `Y`
(`flushStep`), leaving `Bt` zero. A position before the word's end fills `Bt` from the right, so
the byte of a partial last block is its bits read as a number, as `bytesOf` reads it. Every step is
a straight line of primitives and of bit branches between programs of the same skeleton.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift

namespace DecodeAttrTM

abbrev Pm (p : Tape.Prim 24) : Tape.Prog 24 := .prim p

/-- One position. -/
def posStep : Tape.Prog 24 :=
  seqs (Pm (.pop 5 9))
    [Pm (.eq 6 7 11), Pm (.carry orOp 12 11), Pm (.carry subBit 6 8), Pm (.eq 9 10 11),
     Pm (.copy 14 12), Pm (.carry norOp 14 11), Pm (.carry andOp 13 14), condPush 14 15 9,
     Pm (.clear 9), Pm (.clear 11), Pm (.clear 14)]

/-- One bit of `Bt` into `Y`. -/
def flushStep : Tape.Prog 24 := .seq (push 16 15) (sin false 15)

/-- One round: eight positions, then the byte into `Y`. -/
def body : Tape.Prog 24 := .seq (repS posStep 7) (repS flushStep 7)

/-- The words that stay fixed through the rounds. -/
structure Cs where
  p0 : List Bool
  p1 : List Bool
  p2 : List Bool
  q : List Bool
  ql : List Bool
  z0 : List Bool
  o1 : List Bool
  u1 : List Bool
  k8 : List Bool
  u8 : List Bool

/-- The words that change. -/
structure MS where
  qs : List Bool
  lc : List Bool
  e : Bool
  a : Bool
  bt : List Bool
  y : List Bool

/-- The words of a state, with `cw` on the loop counter. -/
def Gl (c : Cs) (m : MS) (cw : List Bool) : List (List Bool) :=
  [c.p0, c.p1, c.p2, c.q, c.ql, m.qs, m.lc, c.z0, c.o1, [], [], [], [m.e], [m.a], [], m.bt, m.y,
    c.u1, cw, c.k8, [], [], [], c.u8]

/-- The store of a state (the loop counter blank). -/
def G (c : Cs) (m : MS) : Tape.Store 24 := ofList (Gl c m [])

/-- One position on the state. -/
def pstep (c : Cs) (m : MS) : MS :=
  let e' := m.e || decide (m.lc = c.z0)
  let v := !e' && !decide (m.qs.take 1 = [])
  { qs := m.qs.tail
    lc := (carryOp subBit m.lc c.o1).2
    e := e'
    a := m.a && v
    bt := if v then (m.bt ++ [hd (m.qs.take 1)]).tail else m.bt
    y := m.y }

/-- One bit of the byte into `Y`. -/
def fstep (m : MS) : MS :=
  { m with y := (m.y ++ [hd m.bt]).tail, bt := (m.bt ++ [false]).tail }

theorem update_G (c : Cs) (m : MS) (cw : List Bool) :
    Function.update (G c m) 18 cw = ofList (Gl c m cw) := by
  rw [G, update_ofList _ _ _ (by simp [Gl])]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_posStep (c : Cs) (m : MS) (cw : List Bool) :
    run posStep (ofList (Gl c m cw)) = ofList (Gl c (pstep c m) cw) := by
  simp only [posStep, seqs, run_seq, run_prim, Prim.apply, run_condPush,
    Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
    update_ofList, List.length_cons, List.length_nil, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT]
  congr 1

set_option maxHeartbeats 1000000 in
theorem run_flushStep (c : Cs) (m : MS) (cw : List Bool) :
    run flushStep (ofList (Gl c m cw)) = ofList (Gl c (fstep m) cw) := by
  simp only [flushStep, run_seq, run_push, run_sin, Gl, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  rfl

/-- One round on the state. -/
def bstep (c : Cs) (m : MS) : MS := fstep^[8] ((pstep c)^[8] m)

theorem run_body (c : Cs) (m : MS) (cw : List Bool) :
    run body (Function.update (G c m) 18 cw) = Function.update (G c (bstep c m)) 18 cw := by
  rw [update_G, update_G, body, run_seq,
    run_repS posStep (fun m => ofList (Gl c m cw)) (pstep c) (fun m => run_posStep c m cw),
    run_repS flushStep (fun m => ofList (Gl c m cw)) fstep (fun m => run_flushStep c m cw)]
  rfl

/-! ### The phases around the rounds -/

/-- The copies of the inputs, the constants of width `W`, the flags, `Bt = 0^8`, and `k` followed
by `000` on tape `19`. -/
def pre : Tape.Prog 24 :=
  seqs (Pm (.copy 5 3))
    [Pm (.copy 6 4), Pm (.copy 7 4), Pm (.carry zeroOp 7 7), Pm (.copy 8 4), Pm (.carry oneOp 8 8),
     Pm (.eq 10 10 13), Pm (.eq 10 13 12),
     Pm (.snoc 15 false), Pm (.snoc 15 false), Pm (.snoc 15 false), Pm (.snoc 15 false),
     Pm (.snoc 15 false), Pm (.snoc 15 false), Pm (.snoc 15 false), Pm (.snoc 15 false),
     Pm (.copy 19 0), Pm (.snoc 19 false), Pm (.snoc 19 false), Pm (.snoc 19 false)]

/-- `1^k` on tape `17`. -/
abbrev una1 : Tape.Prog 24 := unaryB 0 20 21 17 22

/-- `1^(8k)` on tape `23`. -/
abbrev una2 : Tape.Prog 24 := unaryB 19 20 21 23 22

/-- `Y = 0^(8k)` and the loop counter `1^k`. -/
def mid : Tape.Prog 24 := seqs (Pm (.copy 16 23)) [Pm (.carry zeroOp 16 16), Pm (.copy 18 17)]

/-- Position `8 k`: the verdict `A ∧ ¬V` on tape `13`. -/
def fin : Tape.Prog 24 :=
  seqs (Pm (.pop 5 9))
    [Pm (.eq 6 7 11), Pm (.carry orOp 12 11), Pm (.eq 9 10 11), Pm (.copy 14 12),
     Pm (.carry norOp 14 11), Pm (.carry andNotOp 13 14)]

/-- The outputs on tapes `0`, `1`, the rest cleared. -/
def outP : Tape.Prog 24 :=
  seqs (Pm (.copy 0 13))
    [Pm (.copy 1 16), Pm (.clear 2), Pm (.clear 3), Pm (.clear 4), Pm (.clear 5), Pm (.clear 6),
     Pm (.clear 7), Pm (.clear 8), Pm (.clear 9), Pm (.clear 10), Pm (.clear 11), Pm (.clear 12),
     Pm (.clear 13), Pm (.clear 14), Pm (.clear 15), Pm (.clear 16), Pm (.clear 17),
     Pm (.clear 18), Pm (.clear 19), Pm (.clear 20), Pm (.clear 21), Pm (.clear 22),
     Pm (.clear 23)]

/-- The part after `1^(8k)`. -/
def rest : Tape.Prog 24 := seqs mid [.loop 18 body, fin]

/-- Everything but the outputs. -/
def main : Tape.Prog 24 := seqs pre [una1, una2, rest]

/-- The program. -/
def prog : Tape.Prog 24 := .seq main outP

/-- `0^|l|`. -/
abbrev R (l : List Bool) : List Bool := List.replicate l.length false

/-- `0^(|l|-1) 1`. -/
abbrev O (l : List Bool) : List Bool := (List.replicate l.length false ++ [true]).tail

/-- The initial words. -/
def l0 (a0 a1 a2 Q Lb : List Bool) : List (List Bool) :=
  [a0, a1, a2, Q, Lb, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

/-- The words after `pre`. -/
def l1 (a0 a1 a2 Q Lb : List Bool) : List (List Bool) :=
  [a0, a1, a2, Q, Lb, Q, Lb, R Lb, O Lb, [], [], [], [false], [true], [],
    List.replicate 8 false, [], [], [], a0 ++ [false, false, false], [], [], [], []]

set_option maxHeartbeats 1000000 in
theorem run_pre (a0 a1 a2 Q Lb : List Bool) :
    run pre (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) = ofList (l1 a0 a1 a2 Q Lb) := by
  simp only [pre, seqs, run_seq, run_prim, Prim.apply, l0, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  simp [l1, carryOp_zeroOp_snd, carryOp_oneOp_snd]

theorem run_una1 (l : List (List Bool)) (hl : l.length = 24) (h20 : l.getD 20 [] = [])
    (h21 : l.getD 21 [] = []) (h17 : l.getD 17 [] = []) (h22 : l.getD 22 [] = []) :
    run una1 (ofList l : Tape.Store 24) =
      ofList (l.set 17 (List.replicate (bitsVal (l.getD 0 [])) true)) := by
  rw [una1, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ h20 h21 h17 h22, update_ofList _ _ _ (by
      simp [hl])]
  rfl

theorem run_una2 (l : List (List Bool)) (hl : l.length = 24) (h20 : l.getD 20 [] = [])
    (h21 : l.getD 21 [] = []) (h23 : l.getD 23 [] = []) (h22 : l.getD 22 [] = []) :
    run una2 (ofList l : Tape.Store 24) =
      ofList (l.set 23 (List.replicate (bitsVal (l.getD 19 [])) true)) := by
  rw [una2, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ h20 h21 h23 h22, update_ofList _ _ _ (by
      simp [hl])]
  rfl

/-- The words after `1^k`. -/
def l2 (a0 a1 a2 Q Lb : List Bool) : List (List Bool) :=
  (l1 a0 a1 a2 Q Lb).set 17 (List.replicate (bitsVal a0) true)

/-- The words after `1^(8k)`. -/
def l3 (a0 a1 a2 Q Lb : List Bool) : List (List Bool) :=
  (l2 a0 a1 a2 Q Lb).set 23 (List.replicate (bitsVal (a0 ++ [false, false, false])) true)

theorem run_una1' (a0 a1 a2 Q Lb : List Bool) :
    run una1 (ofList (l1 a0 a1 a2 Q Lb) : Tape.Store 24) = ofList (l2 a0 a1 a2 Q Lb) :=
  run_una1 _ rfl rfl rfl rfl rfl

theorem run_una2' (a0 a1 a2 Q Lb : List Bool) :
    run una2 (ofList (l2 a0 a1 a2 Q Lb) : Tape.Store 24) = ofList (l3 a0 a1 a2 Q Lb) :=
  run_una2 _ rfl rfl rfl rfl rfl

/-- The fixed words. -/
def c0 (a0 a1 a2 Q Lb : List Bool) : Cs :=
  ⟨a0, a1, a2, Q, Lb, R Lb, O Lb, List.replicate (bitsVal a0) true, a0 ++ [false, false, false],
    List.replicate (bitsVal (a0 ++ [false, false, false])) true⟩

/-- The state before the rounds. -/
def m0 (a0 Q Lb : List Bool) : MS :=
  ⟨Q, Lb, false, true, List.replicate 8 false,
    List.replicate (bitsVal (a0 ++ [false, false, false])) false⟩

set_option maxHeartbeats 1000000 in
theorem run_mid (a0 a1 a2 Q Lb : List Bool) :
    run mid (ofList (l3 a0 a1 a2 Q Lb) : Tape.Store 24) =
      Function.update (G (c0 a0 a1 a2 Q Lb) (m0 a0 Q Lb)) 18 (List.replicate (bitsVal a0) true) := by
  rw [update_G]
  simp only [mid, l3, l2, l1, seqs, run_seq, run_prim, Prim.apply, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT]
  simp [Gl, c0, m0, carryOp_zeroOp_snd]

/-- The verdict. -/
def okF (c : Cs) (m : MS) : Bool :=
  m.a && !(!(m.e || decide (m.lc = c.z0)) && !decide (m.qs.take 1 = []))

/-- The output words. -/
def outL (b : Bool) (y : List Bool) : List (List Bool) :=
  [[b], y, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

set_option maxHeartbeats 1000000 in
theorem run_fin (c : Cs) (m : MS) :
    run (.seq fin outP) (G c m) = ofList (outL (okF c m) m.y) := by
  simp only [fin, outP, G, seqs, run_seq, run_prim, Prim.apply, Gl, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT]
  simp only [outL, okF, carryOp_one, orOp, andNotOp, norOp, List.headD_cons]

end DecodeAttrTM

end AdvancedCryptography.ExpLUT.Red
