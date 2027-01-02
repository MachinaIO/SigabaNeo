import PE.ExpLUT.ReductionComponent
import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Shift.Blocks
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# The program of the `BPRun` machine

The machine of `BPRun⟨S, b, T, k⟩` runs on `31` tapes:

| tape | content | tape | content |
| --- | --- | --- | --- |
| `0`–`3` | `S b T k` | `4` `5` | the inputs `tab` (`T 2^b b` bits), `xb` (`8 k` bits) |
| `6` `7` | the bits of `tab`, `xb` (popped) | `8` | `S mod 2^b` (`b` bits) |
| `9` | the state `Z` | `10` | the accumulator `ACC` of `S x_i` |
| `11` | the address `U` | `12` | the entry counter `C` |
| `13` | the one-hot register `R` | `14`–`16` | the popped bit, flags |
| `17`–`19` | `1^b`, `0^b`, `0^(b-1) 1` | `20` | `1^T` |
| `21` | `1^(b 2^b)` | `22` `23` | the outputs `u`, `z` (shift registers) |
| `24` `25` | loop counters | `26` | `b` in binary followed by `0^b` |
| `27`–`29` | scratch of `unaryB` | `30` | loop counter |

One step (`stepBody`) multiplies `S` by the next attribute byte modulo `2^b` (eight Horner
rounds on the popped bits of `xb`), forms the address `U = Z + S x_i`, shifts it into the output
`u`, scans the `2^b` entries of the next table block bit by bit, shifting the bits of the entry
whose index (the counter `C`, advanced when the one-hot register `R` wraps) equals `U` into `Z`,
and shifts the new state into the output `z`. Every round is a straight line of primitives and
of bit branches between programs of the same skeleton.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift SigabaNeo.ComponentMachines.RingArithmetic

namespace BPRunTM

abbrev Pm (p : Tape.Prim 31) : Tape.Prog 31 := .prim p

/-- One Horner round: `ACC := 2 ACC + x S` for the next bit `x` of `xb`. -/
def hornerStep : Tape.Prog 31 :=
  seqs (Pm (.pop 7 14)) [sin false 10, condCarry 14 10 8 addBit keepOp, Pm (.clear 14)]

/-- `U := Z + ACC`, `ACC := 0`. -/
def ucomp : Tape.Prog 31 :=
  seqs (Pm (.copy 11 9)) [Pm (.carry addBit 11 10), Pm (.carry zeroOp 10 10)]

/-- One bit of `U` into the output `u`. -/
def oU : Tape.Prog 31 := .seq (push 22 11) (push 11 11)

/-- One bit of the table block. -/
def scanBit : Tape.Prog 31 :=
  seqs (Pm (.pop 6 14))
    [Pm (.eq 12 11 15), condPush 15 9 14, Pm (.copy 16 13), Pm (.pop 16 16), push 13 13,
     condCarry 16 12 19 addBit keepOp, Pm (.clear 14), Pm (.clear 15), Pm (.clear 16)]

/-- One bit of `Z` into the output `z`. -/
def oZ : Tape.Prog 31 := .seq (push 23 9) (push 9 9)

/-- One step of the program. -/
def stepBody : Tape.Prog 31 :=
  seqs (repS hornerStep 7)
    [ucomp, .seq (Pm (.copy 25 17)) (.loop 25 oU), .seq (Pm (.copy 25 21)) (.loop 25 scanBit),
     .seq (Pm (.copy 25 17)) (.loop 25 oZ), Pm (.clear 11)]

/-- The words that stay fixed through the steps. -/
structure Cs where
  p0 : List Bool
  p1 : List Bool
  p2 : List Bool
  p3 : List Bool
  tab : List Bool
  xb : List Bool
  sb : List Bool
  ub : List Bool
  zb : List Bool
  ob : List Bool
  tt : List Bool
  nb : List Bool
  p2b : List Bool

/-- The words that change. -/
@[ext] structure MS where
  tabc : List Bool
  xbc : List Bool
  z : List Bool
  acc : List Bool
  u : List Bool
  c : List Bool
  r : List Bool
  uo : List Bool
  zo : List Bool

/-- The words of a state, with `cw`, `iw` on the loop counters `24`, `25`. -/
def Gl (c : Cs) (m : MS) (cw iw : List Bool) : List (List Bool) :=
  [c.p0, c.p1, c.p2, c.p3, c.tab, c.xb, m.tabc, m.xbc, c.sb, m.z, m.acc, m.u, m.c, m.r, [], [], [],
    c.ub, c.zb, c.ob, c.tt, c.nb, m.uo, m.zo, cw, iw, c.p2b, [], [], [], []]

/-- The store of a state (the loop counters blank). -/
def G (c : Cs) (m : MS) : Tape.Store 31 := ofList (Gl c m [] [])

/-- One Horner round on the state. -/
def hstep (c : Cs) (m : MS) : MS :=
  { m with
    xbc := m.xbc.tail
    acc := if hd (m.xbc.take 1) then (carryOp addBit (m.acc ++ [false]).tail c.sb).2
      else (m.acc ++ [false]).tail }

/-- `U := Z + ACC`, `ACC := 0` on the state. -/
def ustep (m : MS) : MS :=
  { m with u := (carryOp addBit m.z m.acc).2, acc := List.replicate m.acc.length false }

/-- One bit of `U` into `u`. -/
def oUstep (m : MS) : MS := { m with uo := (m.uo ++ [hd m.u]).tail, u := (m.u ++ [hd m.u]).tail }

/-- One bit of the table block on the state. -/
def sstep (c : Cs) (m : MS) : MS :=
  { m with
    tabc := m.tabc.tail
    z := if decide (m.c = m.u) then (m.z ++ [hd (m.tabc.take 1)]).tail else m.z
    r := (m.r ++ [hd m.r]).tail
    c := if hd (m.r.take 1) then (carryOp addBit m.c c.ob).2 else m.c }

/-- One bit of `Z` into `z`. -/
def oZstep (m : MS) : MS := { m with zo := (m.zo ++ [hd m.z]).tail, z := (m.z ++ [hd m.z]).tail }

/-- One step on the state. -/
def stepF (c : Cs) (m : MS) : MS :=
  { (oZstep^[c.ub.length] ((sstep c)^[c.nb.length] (oUstep^[c.ub.length]
      (ustep ((hstep c)^[8] m))))) with u := [] }

theorem update_G (c : Cs) (m : MS) (cw : List Bool) :
    Function.update (G c m) 24 cw = ofList (Gl c m cw []) := by
  rw [G, update_ofList _ _ _ (by simp [Gl])]
  rfl

theorem update_Gl (c : Cs) (m : MS) (cw iw : List Bool) :
    Function.update (ofList (Gl c m cw []) : Tape.Store 31) 25 iw = ofList (Gl c m cw iw) := by
  rw [update_ofList _ _ _ (by simp [Gl])]
  rfl

theorem update_Gl' (c : Cs) (m : MS) (cw iw iw' : List Bool) :
    Function.update (ofList (Gl c m cw iw') : Tape.Store 31) 25 iw = ofList (Gl c m cw iw) := by
  rw [update_ofList _ _ _ (by simp [Gl])]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_hornerStep (c : Cs) (m : MS) (cw iw : List Bool) :
    run hornerStep (ofList (Gl c m cw iw)) = ofList (Gl c (hstep c m) cw iw) := by
  simp only [hornerStep, seqs, run_seq, run_prim, Prim.apply, run_condCarry, run_sin,
    Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
    update_ofList, List.length_cons, List.length_nil, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT]
  congr 1
  simp only [hstep, carryOp_keepOp]

set_option maxHeartbeats 1000000 in
theorem run_ucomp (c : Cs) (m : MS) (cw iw : List Bool) :
    run ucomp (ofList (Gl c m cw iw)) = ofList (Gl c (ustep m) cw iw) := by
  simp only [ucomp, seqs, run_seq, run_prim, Prim.apply,
    Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
    update_ofList, List.length_cons, List.length_nil, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT]
  simp [ustep, carryOp_zeroOp_snd]

set_option maxHeartbeats 1000000 in
theorem run_oU (c : Cs) (m : MS) (cw iw : List Bool) :
    run oU (ofList (Gl c m cw iw)) = ofList (Gl c (oUstep m) cw iw) := by
  simp only [oU, run_seq, run_push, Gl, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  rfl

set_option maxHeartbeats 1000000 in
theorem run_oZ (c : Cs) (m : MS) (cw iw : List Bool) :
    run oZ (ofList (Gl c m cw iw)) = ofList (Gl c (oZstep m) cw iw) := by
  simp only [oZ, run_seq, run_push, Gl, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_scanBit (c : Cs) (m : MS) (cw iw : List Bool) :
    run scanBit (ofList (Gl c m cw iw)) = ofList (Gl c (sstep c m) cw iw) := by
  simp only [scanBit, seqs, run_seq, run_prim, Prim.apply, run_condPush, run_condCarry, run_push,
    Gl, ofList_apply, List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
    update_ofList, List.length_cons, List.length_nil, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT]
  congr 1
  simp only [sstep, carryOp_keepOp]
  rfl

/-- An inner loop over the copy `X` of a fixed word. -/
theorem run_inner (c : Cs) (body : Tape.Prog 31) (f : MS → MS) (cw : List Bool)
    (hcw : ∀ m iw, run body (ofList (Gl c m cw iw)) = ofList (Gl c (f m) cw iw))
    (src : Fin 31) (m : MS) (X : List Bool) (hsrc : (ofList (Gl c m cw []) : Tape.Store 31) src = X) :
    run (.seq (Pm (.copy 25 src)) (.loop 25 body)) (ofList (Gl c m cw [])) =
      ofList (Gl c (f^[X.length] m) cw []) := by
  have h := run_stage 25 body (fun j => ofList (Gl c (f^[j] m) cw [])) X fun j _ w => by
    rw [update_Gl', update_Gl', hcw, Function.iterate_succ_apply']
  simp only [Function.iterate_zero, id] at h
  rw [run_seq, run_prim, Prim.apply, hsrc, h, update_Gl']

/-- One step of the program on the state. -/
theorem run_stepBody (c : Cs) (m : MS) (cw : List Bool) :
    run stepBody (ofList (Gl c m cw [])) = ofList (Gl c (stepF c m) cw []) := by
  simp only [stepBody, seqs]
  rw [run_seq, run_repS hornerStep (fun m => ofList (Gl c m cw [])) (hstep c)
    (fun m => run_hornerStep c m cw []), run_seq, run_ucomp,
    run_seq, run_inner c oU oUstep cw (fun m iw => run_oU c m cw iw) 17 _ c.ub rfl,
    run_seq, run_inner c scanBit (sstep c) cw (fun m iw => run_scanBit c m cw iw) 21 _ c.nb rfl,
    run_seq, run_inner c oZ oZstep cw (fun m iw => run_oZ c m cw iw) 17 _ c.ub rfl,
    run_prim, Prim.apply, update_ofList _ _ _ (by simp [Gl])]
  rfl

/-! ### The phases around the steps -/

/-- The copies of the inputs and of `b`. -/
def pre : Tape.Prog 31 := seqs (Pm (.copy 6 4)) [Pm (.copy 7 5), Pm (.copy 26 1)]

/-- `1^b` on tape `17`. -/
abbrev una1 : Tape.Prog 31 := unaryB 1 27 28 17 29

/-- `1^T` on tape `20`. -/
abbrev una2 : Tape.Prog 31 := unaryB 2 27 28 20 29

/-- `b` followed by `0^b` on tape `26`. -/
def wid : Tape.Prog 31 := .seq (Pm (.copy 24 17)) (fill 24 26 false)

/-- `1^(b 2^b)` on tape `21`. -/
abbrev una3 : Tape.Prog 31 := unaryB 26 27 28 21 29

/-- The registers of width `b`, and the counter `1^T`. -/
def regs : Tape.Prog 31 :=
  seqs (Pm (.copy 18 17))
    [Pm (.carry zeroOp 18 18), Pm (.copy 9 18), Pm (.copy 10 18), Pm (.copy 12 18),
     Pm (.copy 19 18), Pm (.carry oneOp 19 19), Pm (.copy 13 19), Pm (.copy 8 18),
     Pm (.copy 24 20)]

/-- `0^(T b)` on tape `22`. -/
abbrev rep1 : Tape.Prog 31 := rep 24 17 25 22 false

/-- `0^(T b + b)` on tape `23`. -/
def zoP : Tape.Prog 31 := seqs (Pm (.copy 23 22)) [Pm (.copy 24 17), fill 24 23 false]

/-- One bit of `S` into `S mod 2^b`. -/
def sbBody : Tape.Prog 31 := .seq (push 8 25) (Pm (.tail 25))

/-- `S mod 2^b` on tape `8`. -/
def sbP : Tape.Prog 31 := seqs (Pm (.copy 24 0)) [Pm (.copy 25 0), .loop 24 sbBody]

/-- Empty rounds over the words whose squares the time must cover. -/
def pads : Tape.Prog 31 :=
  seqs (padP 24 0 25) [padP 24 4 25, padP 24 5 25, padP 24 17 25, padP 24 20 25, padP 24 21 25]

/-- The steps. -/
def steps : Tape.Prog 31 := .seq (Pm (.copy 24 20)) (.loop 24 stepBody)

/-- The verdict `z_T ≠ 0` on tape `15`, the outputs on tapes `0`–`2`, the rest cleared. -/
def outP : Tape.Prog 31 :=
  seqs (Pm (.eq 9 18 15))
    [Pm (.carry norOp 15 15), Pm (.copy 0 23), Pm (.copy 1 22), Pm (.copy 2 15), Pm (.clear 3),
     Pm (.clear 4), Pm (.clear 5), Pm (.clear 6), Pm (.clear 7), Pm (.clear 8), Pm (.clear 9),
     Pm (.clear 10), Pm (.clear 11), Pm (.clear 12), Pm (.clear 13), Pm (.clear 14),
     Pm (.clear 15), Pm (.clear 16), Pm (.clear 17), Pm (.clear 18), Pm (.clear 19),
     Pm (.clear 20), Pm (.clear 21), Pm (.clear 22), Pm (.clear 23), Pm (.clear 24),
     Pm (.clear 25), Pm (.clear 26), Pm (.clear 27), Pm (.clear 28), Pm (.clear 29),
     Pm (.clear 30)]

/-- The setup. -/
def setup : Tape.Prog 31 := seqs pre [una1, una2, wid, una3, regs, rep1, zoP, sbP]

/-- Everything but the outputs. -/
def main : Tape.Prog 31 := seqs setup [pads, steps]

/-- The program. -/
def prog : Tape.Prog 31 := .seq main outP

/-! ### The setup on lists of words -/

/-- `0^n`. -/
abbrev Z (n : ℕ) : List Bool := List.replicate n false

/-- `1^n`. -/
abbrev U (n : ℕ) : List Bool := List.replicate n true

/-- `0^(n-1) 1`. -/
abbrev O (n : ℕ) : List Bool := (List.replicate n false ++ [true]).tail

/-- The initial words. -/
def l0 (a0 a1 a2 a3 TB XB : List Bool) : List (List Bool) :=
  [a0, a1, a2, a3, TB, XB, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], []]

/-- The words through the setup. -/
def LS (a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p : List Bool) :
    List (List Bool) :=
  [a0, a1, a2, a3, TB, XB, TB, XB, sb, z, acc, [], c, r, [], [], [], ub, zb, ob, tt, nb, uo, zo,
    cw, iw, p, [], [], [], []]

section Setup

variable (a0 a1 a2 a3 TB XB : List Bool)

set_option maxHeartbeats 1000000 in
theorem run_pre : run pre (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31) =
    ofList (LS a0 a1 a2 a3 TB XB [] [] [] [] [] [] [] [] [] [] [] [] [] [] a1) := by
  simp only [pre, seqs, run_seq, run_prim, Prim.apply, l0, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  rfl

theorem run_unaryB' {src dst : Fin 31} (l : List (List Bool)) (hl : l.length = 31)
    (h1 : src ≠ 27) (h2 : src ≠ 28) (h3 : src ≠ dst) (h4 : src ≠ 29) (h6 : (27 : Fin 31) ≠ dst)
    (h8 : (28 : Fin 31) ≠ dst) (h10 : dst ≠ 29)
    (h27 : l.getD 27 [] = []) (h28 : l.getD 28 [] = []) (hd : l.getD dst [] = [])
    (h29 : l.getD 29 [] = []) :
    run (unaryB src 27 28 dst 29) (ofList l : Tape.Store 31) =
      ofList (l.set dst (List.replicate (bitsVal (l.getD src [])) true)) := by
  rw [run_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _ h27 h28 hd h29,
    update_ofList _ _ _ (by simp [hl])]
  rfl

variable (sb z acc c r ub zb ob tt nb uo zo cw iw p : List Bool)

theorem run_una1 :
    run una1 (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r [] zb ob tt nb uo zo cw iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r (U (bitsVal a1)) zb ob tt nb uo zo cw iw p) :=
  run_unaryB' _ rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl

theorem run_una2 :
    run una2 (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob [] nb uo zo cw iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob (U (bitsVal a2)) nb uo zo cw iw p) :=
  run_unaryB' _ rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl

theorem run_una3 :
    run una3 (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt [] uo zo cw iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt (U (bitsVal p)) uo zo cw iw p) :=
  run_unaryB' _ rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl

theorem update_LS_cw (w : List Bool) :
    Function.update (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) 24 w = ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo w iw p) := by
  rw [update_ofList _ _ _ (by simp [LS])]; rfl

theorem update_LS_p (w : List Bool) :
    Function.update (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) 26 w = ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw w) := by
  rw [update_ofList _ _ _ (by simp [LS])]; rfl

theorem update_LS_uo (w : List Bool) :
    Function.update (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) 22 w = ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb w zo cw iw p) := by
  rw [update_ofList _ _ _ (by simp [LS])]; rfl

theorem update_LS_zo (w : List Bool) :
    Function.update (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) 23 w = ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo w cw iw p) := by
  rw [update_ofList _ _ _ (by simp [LS])]; rfl

theorem run_wid :
    run wid (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw
        (p ++ Z ub.length)) := by
  rw [wid, run_seq, run_prim, Prim.apply, update_LS_cw, ← update_LS_cw _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ [] _ _, run_fill' (by decide)]
  simp only [update_LS_cw, update_LS_p]
  rfl

set_option maxHeartbeats 1000000 in
theorem run_regs :
    run regs (ofList (LS a0 a1 a2 a3 TB XB [] [] [] [] [] ub [] [] tt nb uo zo [] iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB (Z ub.length) (Z ub.length) (Z ub.length) (Z ub.length)
        (O ub.length) ub (Z ub.length) (O ub.length) tt nb uo zo tt iw p) := by
  simp only [regs, seqs, run_seq, run_prim, Prim.apply, LS, ofList_apply, List.getD_cons_succ,
    List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList, List.length_cons,
    List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceLT]
  simp [carryOp_zeroOp_snd, carryOp_oneOp_snd]

theorem run_rep1 :
    run rep1 (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb [] zo tt [] p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb (Z (tt.length * ub.length)) zo [] []
        p) := by
  rw [run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ rfl]
  rw [update_LS_uo, update_LS_cw]
  rfl

theorem run_zoP :
    run zoP (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo (uo ++ Z ub.length) [] iw p) := by
  simp only [zoP, seqs, run_seq, run_prim, Prim.apply]
  rw [update_LS_zo, update_LS_cw, ← update_LS_cw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ _,
    run_fill' (by decide)]
  simp only [update_LS_cw, update_LS_zo]
  rfl

theorem run_sbP :
    run sbP (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] [] p)) =
      ofList (LS a0 a1 a2 a3 TB XB ((sb ++ a0).drop a0.length) z acc c r ub zb ob tt nb uo zo [] []
        p) := by
  have h := run_stage 24 sbBody (fun j => ofList (LS a0 a1 a2 a3 TB XB ((sb ++ a0.take j).drop j)
    z acc c r ub zb ob tt nb uo zo [] (a0.drop j) p)) a0 fun j hj w => by
      rw [update_LS_cw, update_LS_cw]
      simp only [sbBody, run_seq, run_push, run_prim, Prim.apply, LS, ofList_apply,
        List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
        List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
        Nat.reduceAdd, Nat.reduceLT]
      rw [shift_take_succ _ _ hj, List.tail_drop]
  simp only [List.take_zero, List.append_nil, List.drop_zero, List.take_length,
    List.drop_length] at h
  have e1 : run (Pm (.copy 24 0))
      (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] [] p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo a0 [] p) := by
    rw [run_prim, Prim.apply, update_ofList _ _ _ (by simp [LS])]; rfl
  have e2 : run (Pm (.copy 25 0))
      (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo a0 [] p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo a0 a0 p) := by
    rw [run_prim, Prim.apply, update_ofList _ _ _ (by simp [LS])]; rfl
  rw [update_LS_cw] at h
  simp only [sbP, seqs, run_seq]
  rw [e1, e2, h, update_LS_cw]

theorem run_pads :
    run pads (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p) := by
  have hp : ∀ X : Fin 31, run (padP 24 X 25)
      (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p)) =
      ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo [] iw p) :=
    fun X => run_padP _ _ _ _ rfl
  simp only [pads, seqs, run_seq]
  rw [hp, hp, hp, hp, hp, hp]

end Setup

theorem update_G24 (c : Cs) (m : MS) (cw : List Bool) :
    Function.update (ofList (Gl c m [] []) : Tape.Store 31) 24 cw = ofList (Gl c m cw []) := by
  rw [update_ofList _ _ _ (by simp [Gl])]
  rfl

theorem run_steps (c : Cs) (m : MS) :
    run steps (ofList (Gl c m [] [])) = ofList (Gl c ((stepF c)^[c.tt.length] m) [] []) := by
  have h := run_loop_iter (σ := MS) 24 stepBody (fun m => ofList (Gl c m [] [])) (stepF c)
    (fun _ => True) (fun a w _ => by rw [update_G24, update_G24]; exact run_stepBody c a w)
    (fun _ _ => trivial) c.tt m trivial
  rw [update_G24, update_G24] at h
  rw [steps, run_seq, run_prim, Prim.apply, update_ofList _ _ _ (by simp [Gl])]
  exact h

/-- The output words. -/
def outL (zo uo : List Bool) (o : Bool) : List (List Bool) :=
  [zo, uo, [o], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], []]

set_option maxHeartbeats 1000000 in
theorem run_outP (c : Cs) (m : MS) :
    run outP (ofList (Gl c m [] [])) = ofList (outL m.zo m.uo (!decide (m.z = c.zb))) := by
  simp only [outP, Gl, seqs, run_seq, run_prim, Prim.apply, ofList_apply,
    List.getD_cons_succ, List.getD_cons_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, update_ofList,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT]
  simp only [outL, carryOp_one, norOp, List.headD_cons, Bool.and_self]

end BPRunTM

end AdvancedCryptography.ExpLUT.Red
