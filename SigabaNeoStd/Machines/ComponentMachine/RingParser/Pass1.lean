import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass1Model

/-!
# Pass 1 of the `ParseInst` machine: the read pass

`pass1 : Prog 16` computes the read pass `p1` of `Spec.lean` on the cell word.

Tapes: `0` the cell word `CL`, `1` `UR` (`m` bits), `2` `UN` (`N` bits), `3` `UK` (`K` bits)
(only the lengths of `1`–`3` matter); outputs `4` `OA`, `5` `OB`; scratch: `6` the rotated cell
word `W`, `7` the flag `AL` (`[alive]`), `8` `T` (a suffix of `W`), `9` `X` (the bit to shift in),
`10` `R` (the rotated copy of `W`), counters `11` (slots), `12` (entries), `13` (rows),
`14` (ring elements), `15` a blank dummy output.

The machine first fills `OA`, `OB` with `m N K` zeros and sets `AL := [true]`; every slot then
shifts its bit into the output tape (`OA` for row `0` of a ring element, `OB` for a value, the
blank dummy for the other rows) and rotates `W` iff the slot is alive, both data-obliviously.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words

namespace Pass1

local notation "cp" i:max j:max => Prog.prim (Prim.copy i j)
local notation "cr" f:max i:max j:max => Prog.prim (Prim.carry f i j)
local notation "cl" i:max => Prog.prim (Prim.clear i)
local notation "tl" i:max => Prog.prim (Prim.tail i)

/-! ### The program -/

/-- One slot: `AL := AL ∧ bit (a + 1)`, shift `AL ∧ bit (a + b + 2)` into `o`, rotate `W` by
`r + 1` iff `AL`. -/
def slot (a b r : ℕ) (o : Fin 16) : Prog 16 :=
  seqs (cp 8 6) [rep (tl 8) a, cr andOp 7 8, rep (tl 8) b, cp 9 7, cr andOp 9 8, push o 9,
    cp 10 6, rep (push 10 10) r, condCarry 7 6 10 takeOp' keepOp, cl 8, cl 9, cl 10]

/-- One entry (or value): `K` slots, rotate `W` by `e + 1`, reset `AL`. -/
def entry (a b r e : ℕ) (o : Fin 16) : Prog 16 :=
  seqs (cp 11 3) [.loop 11 (slot a b r o), rep (push 6 6) e, cr oneOp 7 7]

/-- One row: `N` entries framed three times, then past the closing `10`. -/
def row (o : Fin 16) : Prog 16 :=
  seqs (cp 12 2) [.loop 12 (entry 6 7 15 7 o), rep (push 6 6) 3]

/-- One ring element: row `0` into `OA`, then `N - 1` rows without output. -/
def block : Prog 16 := seqs (row 4) [cp 13 2, tl 13, .loop 13 (row 15)]

/-- The `m` ring elements. -/
def blocks : Prog 16 := .seq (cp 14 1) (.loop 14 block)

/-- The `m N` values, into `OB`. -/
def bpass : Prog 16 := .seq (cp 14 1) (.loop 14 (.seq (cp 13 2) (.loop 13 (entry 0 1 3 1 5))))

/-- The read pass on the prepared tapes. -/
def main : Prog 16 := seqs (cp 6 0) [blocks, rep (push 6 6) 1, bpass]

/-- `OA`, `OB` := `m N K` zeros, `AL := [true]`. -/
def prefill : Prog 16 :=
  seqs (cp 14 1) [.loop 14 (.seq (cp 13 2) (.loop 13 (.seq (cp 11 3)
    (.loop 11 (.seq (.prim (.snoc 4 false)) (.prim (.snoc 5 false))))))), .prim (.cons 7 true)]

/-- Clear the scratch tapes. -/
def cleanup : Prog 16 := .seq (cl 6) (cl 7)

end Pass1

open Pass1 in
/-- **Pass 1 of the `ParseInst` machine** (tapes as in the module documentation). -/
def pass1 : Prog 16 := seqs prefill [main, cleanup]

namespace Pass1

/-! ### Stores -/

/-- The store of the read pass: the inputs, the outputs, the rotated cell word `w`, the flag `al`
and the counters. -/
def St (cl ur un uk oa ob w : List Bool) (al : Bool) (ck ce cw cb : List Bool) : Store 16 :=
  ofList [cl, ur, un, uk, oa, ob, w, [al], [], [], [], ck, ce, cw, cb, []]

theorem carryOp_andOp_one (x : Bool) (ys : List Bool) :
    (carryOp andOp [x] ys).2 = [x && ys.headD false] := rfl

theorem carryOp_oneOp_one (x : Bool) (ys : List Bool) : (carryOp oneOp [x] ys).2 = [true] := rfl

/-- The simp set evaluating programs on stores given as lists. -/
macro "pass1lsimp" : tactic => `(tactic| simp only [seqs, run_seq, run_prim_ofList,
  run_rep_tail_ofList, run_rep_rot_ofList, run_push_ofList, run_condCarry_ofList, tailAt_ofList,
  lapply, List.length_cons, List.length_nil, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
  Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero])

/-! ### Slots -/

section Slot

variable (a b r : ℕ) (cl ur un uk oa ob w : List Bool) (al : Bool) (ck ce cw cb : List Bool)

theorem drop_drop_ab (w : List Bool) :
    List.drop (b + 1) (List.drop (a + 1) w) = List.drop (a + b + 2) w := by
  rw [List.drop_drop]; congr 1; omega

/-- The simp set of a slot. -/
macro "pass1slotsimp" : tactic => `(tactic| simp only [carryOp_andOp_one, gstep, drop_drop_ab,
  headD_drop, hd_cons, shiftIn, rotL, carryOp_keepOp,
  carryOp_takeOp' _ _ (List.length_rotate _ _).symm])

theorem run_slotA :
    run (slot a b r 4) (St cl ur un uk oa ob w al ck ce cw cb) =
      St cl ur un uk (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, oa⟩).v ob
        (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, oa⟩).c
        (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, oa⟩).alive ck ce cw cb := by
  simp only [St, slot]
  pass1lsimp
  pass1slotsimp

theorem run_slotB :
    run (slot a b r 5) (St cl ur un uk oa ob w al ck ce cw cb) =
      St cl ur un uk oa (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, ob⟩).v
        (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, ob⟩).c
        (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, ob⟩).alive ck ce cw cb := by
  simp only [St, slot]
  pass1lsimp
  pass1slotsimp

theorem run_slotD :
    run (slot a b r 15) (St cl ur un uk oa ob w al ck ce cw cb) =
      St cl ur un uk oa ob (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, []⟩).c
        (gstep (a + 1) (a + b + 2) (r + 1) ⟨al, w, []⟩).alive ck ce cw cb := by
  simp only [St, slot]
  pass1lsimp
  pass1slotsimp
  simp

end Slot

/-! ### Entries -/

section Entry

variable (cl ur un uk oa ob : List Bool) (ce cw cb : List Bool)

theorem tailAt_St (i : Fin 16) (cl ur un uk oa ob w : List Bool) (al : Bool)
    (ck ce cw cb : List Bool) :
    tailAt i (St cl ur un uk oa ob w al ck ce cw cb) =
      ofList ([cl, ur, un, uk, oa, ob, w, [al], [], [], [], ck, ce, cw, cb, []].set i
        (([cl, ur, un, uk, oa, ob, w, [al], [], [], [], ck, ce, cw, cb, []] : List (List Bool)).getD
          i []).tail) :=
  tailAt_ofList _ _ rfl

theorem run_entryA (w : List Bool) :
    run (entry 6 7 15 7 4) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk (mE uk.length (w, oa)).2 ob (mE uk.length (w, oa)).1 true [] ce cw cb := by
  have e1 : run (cp 11 3) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk oa ob w true uk ce cw cb := by simp only [St]; pass1lsimp
  have hl := run_loopS 11 (slot 6 7 15 4)
    (fun (s : RS) ck => St cl ur un uk s.v ob s.c s.alive ck ce cw cb) rd3
    (fun s ck => by simp only [tailAt_St]; rfl) (fun s ck => run_slotA 6 7 15 _ _ _ _ _ _ _ _ _ _ _ _)
    (fun s ck => rfl) ⟨true, w, oa⟩ uk
  simp only [entry, seqs, run_seq, e1]
  rw [hl, ← entry_eq]
  simp only [St, rotL]
  pass1lsimp
  simp only [carryOp_oneOp_one]

theorem run_entryD (w : List Bool) :
    run (entry 6 7 15 7 15) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk oa ob (readE uk.length w).2 true [] ce cw cb := by
  have e1 : run (cp 11 3) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk oa ob w true uk ce cw cb := by simp only [St]; pass1lsimp
  have hl := run_loopS 11 (slot 6 7 15 15)
    (fun (s : RS) ck => St cl ur un uk oa ob s.c s.alive ck ce cw cb) rd3
    (fun s ck => by simp only [tailAt_St]; rfl) (fun s ck => run_slotD 6 7 15 _ _ _ _ _ _ _ _ _ _ _ _)
    (fun s ck => rfl) ⟨true, w, []⟩ uk
  simp only [entry, seqs, run_seq, e1]
  have e2 := congrArg Prod.fst (entry_nil uk.length w)
  simp only at e2
  rw [hl, ← e2]
  simp only [St, rotL]
  pass1lsimp
  simp only [carryOp_oneOp_one]

theorem run_entryB (w : List Bool) :
    run (entry 0 1 3 1 5) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk oa (mB uk.length (w, ob)).2 (mB uk.length (w, ob)).1 true [] ce cw cb := by
  have e1 : run (cp 11 3) (St cl ur un uk oa ob w true [] ce cw cb) =
      St cl ur un uk oa ob w true uk ce cw cb := by simp only [St]; pass1lsimp
  have hl := run_loopS 11 (slot 0 1 3 5)
    (fun (s : RS) ck => St cl ur un uk oa s.v s.c s.alive ck ce cw cb) rd1
    (fun s ck => by simp only [tailAt_St]; rfl) (fun s ck => run_slotB 0 1 3 _ _ _ _ _ _ _ _ _ _ _ _)
    (fun s ck => rfl) ⟨true, w, ob⟩ uk
  simp only [entry, seqs, run_seq, e1]
  rw [hl, ← value_eq]
  simp only [St, rotL]
  pass1lsimp
  simp only [carryOp_oneOp_one]

end Entry

/-! ### Rows and ring elements -/

section Rows

variable (cl ur un uk oa ob : List Bool) (cw cb : List Bool)

theorem run_rowA (w : List Bool) :
    run (row 4) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk (mR uk.length un.length (w, oa)).2 ob (mR uk.length un.length (w, oa)).1
        true [] [] cw cb := by
  have e1 : run (cp 12 2) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk oa ob w true [] un cw cb := by simp only [St]; pass1lsimp
  have hl := run_loopS 12 (entry 6 7 15 7 4)
    (fun (x : List Bool × List Bool) ce => St cl ur un uk x.2 ob x.1 true [] ce cw cb)
    (mE uk.length) (fun x ce => by simp only [tailAt_St]; rfl)
    (fun x ce => run_entryA _ _ _ _ _ _ _ _ _ _) (fun x ce => rfl) (w, oa) un
  simp only [row, seqs, run_seq, e1]
  rw [hl]
  simp only [St, mR, rotL]
  pass1lsimp

theorem run_rowD (oa w : List Bool) :
    run (row 15) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk oa ob (mD uk.length un.length w) true [] [] cw cb := by
  have e1 : run (cp 12 2) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk oa ob w true [] un cw cb := by simp only [St]; pass1lsimp
  have hl := run_loopS 12 (entry 6 7 15 7 15)
    (fun (c : List Bool) ce => St cl ur un uk oa ob c true [] ce cw cb)
    (fun c => (readE uk.length c).2) (fun x ce => by simp only [tailAt_St]; rfl)
    (fun x ce => run_entryD _ _ _ _ _ _ _ _ _ _) (fun x ce => rfl) w un
  simp only [row, seqs, run_seq, e1]
  rw [hl]
  simp only [St, mD, rotL]
  pass1lsimp

theorem run_block (w : List Bool) :
    run block (St cl ur un uk oa ob w true [] [] [] cb) =
      St cl ur un uk (mBl uk.length un.length (w, oa)).2 ob (mBl uk.length un.length (w, oa)).1
        true [] [] [] cb := by
  have e1 : ∀ c v, run (cp 13 2) (St cl ur un uk v ob c true [] [] [] cb) =
      St cl ur un uk v ob c true [] [] un cb := by
    intro c v; simp only [St]; pass1lsimp
  have e2 : ∀ c v, run (tl 13) (St cl ur un uk v ob c true [] [] un cb) =
      St cl ur un uk v ob c true [] [] un.tail cb := by
    intro c v; simp only [St]; pass1lsimp
  have hl := run_loopS 13 (row 15)
    (fun (c : List Bool) cw => St cl ur un uk (mR uk.length un.length (w, oa)).2 ob c true [] [] cw cb)
    (mD uk.length un.length) (fun x cw => by simp only [tailAt_St]; rfl)
    (fun x cw => run_rowD _ _ _ _ _ _ _ _ _) (fun x cw => rfl)
  simp only [block, seqs, run_seq, run_rowA, e1, e2, hl, List.length_tail]
  rfl

theorem run_blocks (w : List Bool) :
    run blocks (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk ((mBl uk.length un.length)^[ur.length] (w, oa)).2 ob
        ((mBl uk.length un.length)^[ur.length] (w, oa)).1 true [] [] [] [] := by
  have e1 : run (cp 14 1) (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk oa ob w true [] [] [] ur := by simp only [St]; pass1lsimp
  have hl := run_loopS 14 block
    (fun (x : List Bool × List Bool) cb => St cl ur un uk x.2 ob x.1 true [] [] [] cb)
    (mBl uk.length un.length) (fun x cb => by simp only [tailAt_St]; rfl)
    (fun x cb => run_block _ _ _ _ _ _ _ _) (fun x cb => rfl) (w, oa) ur
  simp only [blocks, run_seq, e1]
  exact hl

theorem run_bpass (w : List Bool) :
    run bpass (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk oa ((fun x => (mB uk.length)^[un.length] x)^[ur.length] (w, ob)).2
        ((fun x => (mB uk.length)^[un.length] x)^[ur.length] (w, ob)).1 true [] [] [] [] := by
  have e1 : run (cp 14 1) (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk oa ob w true [] [] [] ur := by simp only [St]; pass1lsimp
  have hin : ∀ (x : List Bool × List Bool) cb,
      run (.seq (cp 13 2) (.loop 13 (entry 0 1 3 1 5))) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        St cl ur un uk oa ((mB uk.length)^[un.length] x).2 ((mB uk.length)^[un.length] x).1 true
          [] [] [] cb := by
    intro x cb
    have e2 : run (cp 13 2) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        St cl ur un uk oa x.2 x.1 true [] [] un cb := by simp only [St]; pass1lsimp
    have hl := run_loopS 13 (entry 0 1 3 1 5)
      (fun (y : List Bool × List Bool) cw => St cl ur un uk oa y.2 y.1 true [] [] cw cb)
      (mB uk.length) (fun y cw => by simp only [tailAt_St]; rfl)
      (fun y cw => run_entryB _ _ _ _ _ _ _ _ _ _) (fun y cw => rfl) x un
    rw [run_seq, e2]
    exact hl
  have hl := run_loopS 14 _
    (fun (x : List Bool × List Bool) cb => St cl ur un uk oa x.2 x.1 true [] [] [] cb)
    (fun x => (mB uk.length)^[un.length] x) (fun x cb => by simp only [tailAt_St]; rfl)
    hin (fun x cb => rfl) (w, ob) ur
  simp only [bpass, run_seq, e1]
  exact hl

/-- The word of the cell tape after the ring elements. -/
def wAfter (cl ur un uk : List Bool) : List Bool :=
  rotL 2 ((mBl uk.length un.length)^[ur.length] (cl, List.replicate
    (ur.length * un.length * uk.length) false)).1

theorem run_main :
    run main (St cl ur un uk (List.replicate (ur.length * un.length * uk.length) false)
      (List.replicate (ur.length * un.length * uk.length) false) [] true [] [] [] []) =
      St cl ur un uk ((p1 ur.length un.length uk.length cl).1.map List.flatten).flatten
        (p1 ur.length un.length uk.length cl).2.flatten
        ((fun x => (mB uk.length)^[un.length] x)^[ur.length] (wAfter cl ur un uk,
          List.replicate (ur.length * un.length * uk.length) false)).1 true [] [] [] [] := by
  obtain ⟨h1, h2⟩ := p1_eq ur.length un.length uk.length cl
  have e1 : ∀ v, run (cp 6 0) (St cl ur un uk v v [] true [] [] [] []) =
      St cl ur un uk v v cl true [] [] [] [] := by intro v; simp only [St]; pass1lsimp
  have e2 : ∀ v₁ v₂ c, run (rep (push 6 6) 1) (St cl ur un uk v₁ v₂ c true [] [] [] []) =
      St cl ur un uk v₁ v₂ (rotL 2 c) true [] [] [] [] := by
    intro v₁ v₂ c; simp only [St, rotL]; pass1lsimp
  simp only [main, seqs, run_seq, e1, run_blocks, e2, run_bpass]
  rw [h1, ← h2]
  rfl

end Rows

/-! ### Preparation and cleanup -/

section Prefill

variable (cl ur un uk : List Bool)

/-- The stores of the preparation. -/
def Pf (oa ob ck cw cb : List Bool) : Store 16 :=
  ofList [cl, ur, un, uk, oa, ob, [], [], [], [], [], ck, [], cw, cb, []]

/-- Append `n` zeros to both outputs. -/
def app (n : ℕ) (x : List Bool × List Bool) : List Bool × List Bool :=
  (x.1 ++ List.replicate n false, x.2 ++ List.replicate n false)

theorem app_iter (n : ℕ) : ∀ (j : ℕ) (x : List Bool × List Bool), (app n)^[j] x = app (j * n) x
  | 0, x => by simp [app]
  | j + 1, x => by
    rw [Function.iterate_succ_apply', app_iter n j]
    simp [app, Nat.add_mul, Nat.add_comm]

theorem tailAt_Pf (i : Fin 16) (oa ob ck cw cb : List Bool) :
    tailAt i (Pf cl ur un uk oa ob ck cw cb) =
      ofList ([cl, ur, un, uk, oa, ob, [], [], [], [], [], ck, [], cw, cb, []].set i
        (([cl, ur, un, uk, oa, ob, [], [], [], [], [], ck, [], cw, cb, []] :
          List (List Bool)).getD i []).tail) :=
  tailAt_ofList _ _ rfl

/-- The innermost loop of the preparation. -/
def pfK : Prog 16 := .loop 11 (.seq (.prim (.snoc 4 false)) (.prim (.snoc 5 false)))
/-- The middle loop of the preparation. -/
def pfN : Prog 16 := .loop 13 (.seq (cp 11 3) pfK)
/-- The outer loop of the preparation. -/
def pfM : Prog 16 := .loop 14 (.seq (cp 13 2) pfN)

theorem prefill_eq : prefill = seqs (cp 14 1) [pfM, .prim (.cons 7 true)] := rfl

theorem run_pfK (x : List Bool × List Bool) (cw cb : List Bool) :
    run pfK (Pf cl ur un uk x.1 x.2 uk cw cb) =
      Pf cl ur un uk (app uk.length x).1 (app uk.length x).2 [] cw cb := by
  have hl := run_loopS 11 (.seq (.prim (.snoc 4 false)) (.prim (.snoc 5 false)))
    (fun (y : List Bool × List Bool) ck => Pf cl ur un uk y.1 y.2 ck cw cb) (app 1)
    (fun y ck => by simp only [tailAt_Pf]; rfl)
    (fun y ck => by simp only [Pf, app]; pass1lsimp; simp) (fun y ck => rfl) x uk
  rw [pfK, hl, app_iter, Nat.mul_one]

theorem run_pfN (x : List Bool × List Bool) (cb : List Bool) :
    run pfN (Pf cl ur un uk x.1 x.2 [] un cb) =
      Pf cl ur un uk (app (un.length * uk.length) x).1 (app (un.length * uk.length) x).2 [] [] cb := by
  have hl := run_loopS 13 (.seq (cp 11 3) pfK)
    (fun (y : List Bool × List Bool) cw => Pf cl ur un uk y.1 y.2 [] cw cb) (app uk.length)
    (fun y cw => by simp only [tailAt_Pf]; rfl)
    (fun y cw => by
      have e : run (cp 11 3) (Pf cl ur un uk y.1 y.2 [] cw cb) = Pf cl ur un uk y.1 y.2 uk cw cb := by
        simp only [Pf]; pass1lsimp
      rw [run_seq, e, run_pfK]) (fun y cw => rfl) x un
  rw [pfN, hl, app_iter]

theorem run_pfM (x : List Bool × List Bool) :
    run pfM (Pf cl ur un uk x.1 x.2 [] [] ur) =
      Pf cl ur un uk (app (ur.length * (un.length * uk.length)) x).1
        (app (ur.length * (un.length * uk.length)) x).2 [] [] [] := by
  have hl := run_loopS 14 (.seq (cp 13 2) pfN)
    (fun (y : List Bool × List Bool) cb => Pf cl ur un uk y.1 y.2 [] [] cb)
    (app (un.length * uk.length))
    (fun y cb => by simp only [tailAt_Pf]; rfl)
    (fun y cb => by
      have e : run (cp 13 2) (Pf cl ur un uk y.1 y.2 [] [] cb) = Pf cl ur un uk y.1 y.2 [] un cb := by
        simp only [Pf]; pass1lsimp
      rw [run_seq, e, run_pfN]) (fun y cb => rfl) x ur
  rw [pfM, hl, app_iter]

theorem run_prefill :
    run prefill (Pf cl ur un uk [] [] [] [] []) =
      St cl ur un uk (List.replicate (ur.length * un.length * uk.length) false)
        (List.replicate (ur.length * un.length * uk.length) false) [] true [] [] [] [] := by
  have e : run (cp 14 1) (Pf cl ur un uk [] [] [] [] []) = Pf cl ur un uk [] [] [] [] ur := by
    simp only [Pf]; pass1lsimp
  have := run_pfM cl ur un uk ([], [])
  simp only [prefill_eq, seqs, run_seq, e, this]
  simp only [Pf, St, app, List.nil_append, Nat.mul_assoc]
  pass1lsimp

end Prefill

/-! ### Charged time -/

section Time

variable (M : ℕ)

/-- `L c`, or `1` for `L = 0`: the rounds of a loop. -/
def lp (L c : ℕ) : ℕ := if L = 0 then 1 else L * c

theorem ite_lp (w : List Bool) (c : ℕ) : (if w = [] then 1 else w.length * c) = lp w.length c := by
  simp [lp, List.length_eq_zero_iff]

theorem le_lp (L c : ℕ) : L * c ≤ lp L c := by unfold lp; split_ifs <;> simp_all
theorem lp_le (L c : ℕ) : lp L c ≤ L * c + 1 := by unfold lp; split_ifs <;> simp_all

theorem cnt_seq' (p q : Prog 16) (t : Store 16) : cnt M (.seq p q) t = cnt M p t + cnt M q (run p t) :=
  rfl

theorem cnt_prim' (p : Prim 16) (t : Store 16) : cnt M (.prim p) t = 2 * (M + p.pad) + 3 := rfl

/-- The time of a slot. -/
def cS (a b r : ℕ) : ℕ := (a + b + 10) * (2 * M + 3) + (r + 3) * (2 * M + 4)

theorem cnt_slot (a b r : ℕ) (o : Fin 16) (t : Store 16) : cnt M (slot a b r o) t = cS M a b r := by
  simp only [slot, seqs, cnt_seq', cnt_rep M _ (cnt_prim' M _) _, cnt_rep M _ (cnt_push M _ _) _,
    cnt_push, cnt_condCarry, cnt_prim', Prim.pad, cS]
  ring

/-- The time of an entry. -/
def cE (a b r e K : ℕ) : ℕ :=
  (2 * M + 3) + (1 + lp K (2 * M + 4 + cS M a b r)) + (e + 1) * (2 * M + 4) + (2 * M + 3)

theorem cnt_entry_of (a b r e : ℕ) (o : Fin 16) (t : Store 16) (G : RS → List Bool → Store 16)
    (f : RS → RS) (a0 : RS) (uk : List Bool) (e1 : run (cp 11 3) t = G a0 uk)
    (hG : ∀ x w, tailAt 11 (G x w) = G x w.tail) (hb : ∀ x w, run (slot a b r o) (G x w) = G (f x) w)
    (hc : ∀ x w, G x w 11 = w) : cnt M (entry a b r e o) t = cE M a b r e uk.length := by
  simp only [entry, seqs, cnt_seq', e1, cnt_rep M _ (cnt_push M _ _) _, cnt_prim', Prim.pad,
    cnt_loopS 11 _ G f hG hb hc M _ (fun x w => cnt_slot M a b r o _) a0 uk, ite_lp, cE]
  ring

end Time

section TimeLevels

variable (M : ℕ) (cl ur un uk oa ob : List Bool)

theorem cnt_entryA (w ce cw cb : List Bool) :
    cnt M (entry 6 7 15 7 4) (St cl ur un uk oa ob w true [] ce cw cb) = cE M 6 7 15 7 uk.length :=
  cnt_entry_of M 6 7 15 7 4 _ (fun (s : RS) ck => St cl ur un uk s.v ob s.c s.alive ck ce cw cb) rd3
    ⟨true, w, oa⟩ uk (by simp only [St]; pass1lsimp) (fun s ck => by simp only [tailAt_St]; rfl)
    (fun s ck => run_slotA 6 7 15 _ _ _ _ _ _ _ _ _ _ _ _) (fun s ck => rfl)

theorem cnt_entryD (w ce cw cb : List Bool) :
    cnt M (entry 6 7 15 7 15) (St cl ur un uk oa ob w true [] ce cw cb) = cE M 6 7 15 7 uk.length :=
  cnt_entry_of M 6 7 15 7 15 _ (fun (s : RS) ck => St cl ur un uk oa ob s.c s.alive ck ce cw cb) rd3
    ⟨true, w, []⟩ uk (by simp only [St]; pass1lsimp) (fun s ck => by simp only [tailAt_St]; rfl)
    (fun s ck => run_slotD 6 7 15 _ _ _ _ _ _ _ _ _ _ _ _) (fun s ck => rfl)

theorem cnt_entryB (w ce cw cb : List Bool) :
    cnt M (entry 0 1 3 1 5) (St cl ur un uk oa ob w true [] ce cw cb) = cE M 0 1 3 1 uk.length :=
  cnt_entry_of M 0 1 3 1 5 _ (fun (s : RS) ck => St cl ur un uk oa s.v s.c s.alive ck ce cw cb) rd1
    ⟨true, w, ob⟩ uk (by simp only [St]; pass1lsimp) (fun s ck => by simp only [tailAt_St]; rfl)
    (fun s ck => run_slotB 0 1 3 _ _ _ _ _ _ _ _ _ _ _ _) (fun s ck => rfl)

/-- The time of a row. -/
def cR (N K : ℕ) : ℕ := (2 * M + 3) + (1 + lp N (2 * M + 4 + cE M 6 7 15 7 K)) + 4 * (2 * M + 4)

theorem cnt_rowA (w cw cb : List Bool) :
    cnt M (row 4) (St cl ur un uk oa ob w true [] [] cw cb) = cR M un.length uk.length := by
  have e1 : run (cp 12 2) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk oa ob w true [] un cw cb := by simp only [St]; pass1lsimp
  simp only [row, seqs, cnt_seq', e1, cnt_rep M _ (cnt_push M _ _) _, cnt_prim', Prim.pad,
    cnt_loopS 12 (entry 6 7 15 7 4)
      (fun (x : List Bool × List Bool) ce => St cl ur un uk x.2 ob x.1 true [] ce cw cb)
      (mE uk.length) (fun x ce => by simp only [tailAt_St]; rfl)
      (fun x ce => run_entryA _ _ _ _ _ _ _ _ _ _) (fun x ce => rfl) M _
      (fun x ce => cnt_entryA M _ _ _ _ _ _ _ _ _ _) (w, oa) un, ite_lp, cR]
  ring

theorem cnt_rowD (w cw cb : List Bool) :
    cnt M (row 15) (St cl ur un uk oa ob w true [] [] cw cb) = cR M un.length uk.length := by
  have e1 : run (cp 12 2) (St cl ur un uk oa ob w true [] [] cw cb) =
      St cl ur un uk oa ob w true [] un cw cb := by simp only [St]; pass1lsimp
  simp only [row, seqs, cnt_seq', e1, cnt_rep M _ (cnt_push M _ _) _, cnt_prim', Prim.pad,
    cnt_loopS 12 (entry 6 7 15 7 15)
      (fun (c : List Bool) ce => St cl ur un uk oa ob c true [] ce cw cb)
      (fun c => (readE uk.length c).2) (fun x ce => by simp only [tailAt_St]; rfl)
      (fun x ce => run_entryD _ _ _ _ _ _ _ _ _ _) (fun x ce => rfl) M _
      (fun x ce => cnt_entryD M _ _ _ _ _ _ _ _ _ _) w un, ite_lp, cR]
  ring

/-- The time of a ring element. -/
def cBl (N K : ℕ) : ℕ :=
  cR M N K + (2 * M + 3) + (2 * M + 3) + (1 + lp (N - 1) (2 * M + 4 + cR M N K))

theorem cnt_block (w cb : List Bool) :
    cnt M block (St cl ur un uk oa ob w true [] [] [] cb) = cBl M un.length uk.length := by
  have e1 : ∀ c v, run (cp 13 2) (St cl ur un uk v ob c true [] [] [] cb) =
      St cl ur un uk v ob c true [] [] un cb := by
    intro c v; simp only [St]; pass1lsimp
  have e2 : ∀ c v, run (tl 13) (St cl ur un uk v ob c true [] [] un cb) =
      St cl ur un uk v ob c true [] [] un.tail cb := by
    intro c v; simp only [St]; pass1lsimp
  simp only [block, seqs, cnt_seq', run_rowA, e1, e2, cnt_prim', Prim.pad, cnt_rowA,
    cnt_loopS 13 (row 15)
      (fun (c : List Bool) cw => St cl ur un uk (mR uk.length un.length (w, oa)).2 ob c true [] [] cw cb)
      (mD uk.length un.length) (fun x cw => by simp only [tailAt_St]; rfl)
      (fun x cw => run_rowD _ _ _ _ _ _ _ _ _) (fun x cw => rfl) M _
      (fun x cw => cnt_rowD M _ _ _ _ _ _ _ _ _), ite_lp]
  simp only [List.length_tail, cBl]
  ring

/-- The time of the ring elements. -/
def cBls (m N K : ℕ) : ℕ := (2 * M + 3) + (1 + lp m (2 * M + 4 + cBl M N K))

theorem cnt_blocks (w : List Bool) :
    cnt M blocks (St cl ur un uk oa ob w true [] [] [] []) =
      cBls M ur.length un.length uk.length := by
  have e1 : run (cp 14 1) (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk oa ob w true [] [] [] ur := by simp only [St]; pass1lsimp
  simp only [blocks, cnt_seq', e1, cnt_prim', Prim.pad,
    cnt_loopS 14 block
      (fun (x : List Bool × List Bool) cb => St cl ur un uk x.2 ob x.1 true [] [] [] cb)
      (mBl uk.length un.length) (fun x cb => by simp only [tailAt_St]; rfl)
      (fun x cb => run_block _ _ _ _ _ _ _ _) (fun x cb => rfl) M _
      (fun x cb => cnt_block M _ _ _ _ _ _ _ _) (w, oa) ur, ite_lp, cBls]
  ring

/-- The time of the values. -/
def cBp (m N K : ℕ) : ℕ :=
  (2 * M + 3) + (1 + lp m (2 * M + 4 + ((2 * M + 3) + (1 + lp N (2 * M + 4 + cE M 0 1 3 1 K)))))

theorem cnt_bpass (w : List Bool) :
    cnt M bpass (St cl ur un uk oa ob w true [] [] [] []) =
      cBp M ur.length un.length uk.length := by
  have e1 : run (cp 14 1) (St cl ur un uk oa ob w true [] [] [] []) =
      St cl ur un uk oa ob w true [] [] [] ur := by simp only [St]; pass1lsimp
  have hin : ∀ (x : List Bool × List Bool) cb,
      cnt M (.seq (cp 13 2) (.loop 13 (entry 0 1 3 1 5))) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        (2 * M + 3) + (1 + lp un.length (2 * M + 4 + cE M 0 1 3 1 uk.length)) := by
    intro x cb
    have e2 : run (cp 13 2) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        St cl ur un uk oa x.2 x.1 true [] [] un cb := by simp only [St]; pass1lsimp
    simp only [cnt_seq', e2, cnt_prim', Prim.pad,
      cnt_loopS 13 (entry 0 1 3 1 5)
        (fun (y : List Bool × List Bool) cw => St cl ur un uk oa y.2 y.1 true [] [] cw cb)
        (mB uk.length) (fun y cw => by simp only [tailAt_St]; rfl)
        (fun y cw => run_entryB _ _ _ _ _ _ _ _ _ _) (fun y cw => rfl) M _
        (fun y cw => cnt_entryB M _ _ _ _ _ _ _ _ _ _) x un, ite_lp]
    ring
  have hrun : ∀ (x : List Bool × List Bool) cb,
      run (.seq (cp 13 2) (.loop 13 (entry 0 1 3 1 5))) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        St cl ur un uk oa ((mB uk.length)^[un.length] x).2 ((mB uk.length)^[un.length] x).1 true
          [] [] [] cb := by
    intro x cb
    have e2 : run (cp 13 2) (St cl ur un uk oa x.2 x.1 true [] [] [] cb) =
        St cl ur un uk oa x.2 x.1 true [] [] un cb := by simp only [St]; pass1lsimp
    have hl := run_loopS 13 (entry 0 1 3 1 5)
      (fun (y : List Bool × List Bool) cw => St cl ur un uk oa y.2 y.1 true [] [] cw cb)
      (mB uk.length) (fun y cw => by simp only [tailAt_St]; rfl)
      (fun y cw => run_entryB _ _ _ _ _ _ _ _ _ _) (fun y cw => rfl) x un
    rw [run_seq, e2]
    exact hl
  simp only [bpass, cnt_seq', e1, cnt_prim', Prim.pad,
    cnt_loopS 14 _
      (fun (x : List Bool × List Bool) cb => St cl ur un uk oa x.2 x.1 true [] [] [] cb)
      (fun x => (mB uk.length)^[un.length] x) (fun x cb => by simp only [tailAt_St]; rfl)
      hrun (fun x cb => rfl) M _ hin (w, ob) ur, ite_lp, cBp]
  ring

/-- The time of the read pass on the prepared tapes. -/
def cMain (m N K : ℕ) : ℕ := (2 * M + 3) + cBls M m N K + 2 * (2 * M + 4) + cBp M m N K

theorem cnt_main :
    cnt M main (St cl ur un uk (List.replicate (ur.length * un.length * uk.length) false)
      (List.replicate (ur.length * un.length * uk.length) false) [] true [] [] [] []) =
      cMain M ur.length un.length uk.length := by
  have e1 : ∀ v, run (cp 6 0) (St cl ur un uk v v [] true [] [] [] []) =
      St cl ur un uk v v cl true [] [] [] [] := by intro v; simp only [St]; pass1lsimp
  have e2 : ∀ v₁ v₂ c, run (rep (push 6 6) 1) (St cl ur un uk v₁ v₂ c true [] [] [] []) =
      St cl ur un uk v₁ v₂ (rotL 2 c) true [] [] [] [] := by
    intro v₁ v₂ c; simp only [St, rotL]; pass1lsimp
  simp only [main, seqs, cnt_seq', e1, run_blocks, e2, cnt_prim', Prim.pad, cnt_blocks,
    cnt_rep M _ (cnt_push M _ _) _, cnt_bpass, cMain]
  ring

/-- The time of the preparation. -/
def cPf (m N K : ℕ) : ℕ := (2 * M + 3) + (1 + lp m (2 * M + 4 + ((2 * M + 3) + (1 + lp N
  (2 * M + 4 + ((2 * M + 3) + (1 + lp K (2 * M + 4 + 2 * (2 * M + 5))))))))) + (2 * M + 5)

theorem cnt_prefill :
    cnt M prefill (Pf cl ur un uk [] [] [] [] []) = cPf M ur.length un.length uk.length := by
  have e : run (cp 14 1) (Pf cl ur un uk [] [] [] [] []) = Pf cl ur un uk [] [] [] [] ur := by
    simp only [Pf]; pass1lsimp
  have hK : ∀ (y : List Bool × List Bool) cw cb, cnt M pfK (Pf cl ur un uk y.1 y.2 uk cw cb) =
      1 + lp uk.length (2 * M + 4 + 2 * (2 * M + 5)) := by
    intro y cw cb
    rw [pfK, cnt_loopS 11 (.seq (.prim (.snoc 4 false)) (.prim (.snoc 5 false)))
      (fun (y : List Bool × List Bool) ck => Pf cl ur un uk y.1 y.2 ck cw cb) (app 1)
      (fun y ck => by simp only [tailAt_Pf]; rfl)
      (fun y ck => by simp only [Pf, app]; pass1lsimp; simp) (fun y ck => rfl) M (2 * (2 * M + 5))
      (fun y ck => by simp only [cnt_seq', cnt_prim', Prim.pad]; ring) y uk, ite_lp]
  have hN : ∀ (y : List Bool × List Bool) cb, cnt M pfN (Pf cl ur un uk y.1 y.2 [] un cb) =
      1 + lp un.length (2 * M + 4 + ((2 * M + 3) + (1 + lp uk.length (2 * M + 4 +
        2 * (2 * M + 5))))) := by
    intro y cb
    have e : ∀ (y : List Bool × List Bool) cw,
        run (cp 11 3) (Pf cl ur un uk y.1 y.2 [] cw cb) = Pf cl ur un uk y.1 y.2 uk cw cb := by
      intro y cw; simp only [Pf]; pass1lsimp
    rw [pfN, cnt_loopS 13 (.seq (cp 11 3) pfK)
      (fun (y : List Bool × List Bool) cw => Pf cl ur un uk y.1 y.2 [] cw cb) (app uk.length)
      (fun y cw => by simp only [tailAt_Pf]; rfl)
      (fun y cw => by rw [run_seq, e, run_pfK]) (fun y cw => rfl) M _
      (fun y cw => by rw [cnt_seq', e, hK, cnt_prim']) y un, ite_lp]
    rfl
  have e2 : ∀ (y : List Bool × List Bool) cb,
      run (cp 13 2) (Pf cl ur un uk y.1 y.2 [] [] cb) = Pf cl ur un uk y.1 y.2 [] un cb := by
    intro y cb; simp only [Pf]; pass1lsimp
  rw [prefill_eq]
  simp only [seqs, cnt_seq', e, cnt_prim', Prim.pad]
  rw [pfM, cnt_loopS 14 (.seq (cp 13 2) pfN)
    (fun (y : List Bool × List Bool) cb => Pf cl ur un uk y.1 y.2 [] [] cb)
    (app (un.length * uk.length)) (fun y cb => by simp only [tailAt_Pf]; rfl)
    (fun y cb => by rw [run_seq, e2, run_pfN]) (fun y cb => rfl) M _
    (fun y cb => by rw [cnt_seq', e2, hN, cnt_prim']) ([], []) ur, ite_lp, cPf]
  simp only [Prim.pad]
  ring_nf

end TimeLevels

/-! ### Bounds on the charged time -/

section Bounds

variable (M : ℕ)

theorem cS_le_3 : cS M 6 7 15 ≤ 141 * (M + 1) := by unfold cS; omega
theorem cS_le_1 : cS M 0 1 3 ≤ 141 * (M + 1) := by unfold cS; omega
theorem le_cS (a b r : ℕ) : M ≤ cS M a b r := by unfold cS; nlinarith

theorem cE_le {a b r e K : ℕ} (hS : cS M a b r ≤ 141 * (M + 1)) (he : e ≤ 7) (hK : 1 ≤ K) :
    cE M a b r e K ≤ 185 * (K * (M + 1)) := by
  unfold cE
  have h1 := lp_le K (2 * M + 4 + cS M a b r)
  have h2 : K * (2 * M + 4 + cS M a b r) ≤ K * (145 * (M + 1)) := Nat.mul_le_mul_left _ (by omega)
  have h3 : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  have h4 : (e + 1) * (2 * M + 4) ≤ 8 * (2 * M + 4) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem le_cE (a b r e K : ℕ) : K * cS M a b r ≤ cE M a b r e K := by
  unfold cE
  have := le_lp K (2 * M + 4 + cS M a b r)
  have : K * cS M a b r ≤ K * (2 * M + 4 + cS M a b r) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem cR_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) : cR M N K ≤ 210 * (N * K * (M + 1)) := by
  unfold cR
  have hE := cE_le M (cS_le_3 M) (le_refl 7) hK
  have h1 := lp_le N (2 * M + 4 + cE M 6 7 15 7 K)
  have h2 : N * (2 * M + 4 + cE M 6 7 15 7 K) ≤ N * (4 * (M + 1) + 185 * (K * (M + 1))) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : M + 1 ≤ N * K * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hN hK)
  have h4 : N * (M + 1) ≤ N * K * (M + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK)
  nlinarith

theorem le_cR (N K : ℕ) : N * cE M 6 7 15 7 K ≤ cR M N K := by
  unfold cR
  have := le_lp N (2 * M + 4 + cE M 6 7 15 7 K)
  have : N * cE M 6 7 15 7 K ≤ N * (2 * M + 4 + cE M 6 7 15 7 K) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem cBl_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) : cBl M N K ≤ 222 * (N * N * K * (M + 1)) := by
  unfold cBl
  have hR := cR_le M hN hK
  have h1 := lp_le (N - 1) (2 * M + 4 + cR M N K)
  have h2 : (N - 1) * (2 * M + 4 + cR M N K) ≤ (N - 1) * (4 * (M + 1) + 210 * (N * K * (M + 1))) :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have h3 : M + 1 ≤ (n + 1) * (n + 1) * K * (M + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hK)
  have h4 : n * (M + 1) ≤ (n + 1) * (n + 1) * K * (M + 1) := by
    have : n ≤ (n + 1) * (n + 1) * K := by nlinarith
    exact Nat.mul_le_mul_right _ this
  nlinarith

theorem le_cBl {N K : ℕ} (hN : 1 ≤ N) : N * cR M N K ≤ cBl M N K := by
  unfold cBl
  have := le_lp (N - 1) (2 * M + 4 + cR M N K)
  have : (N - 1) * cR M N K ≤ (N - 1) * (2 * M + 4 + cR M N K) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  nlinarith

/-- The time of pass 1. -/
def cT (m N K : ℕ) : ℕ := cPf M m N K + cMain M m N K + 2 * (2 * M + 3)

theorem le_cT {m N K : ℕ} (hN : 1 ≤ N) : m * N * N * K * M ≤ cT M m N K := by
  have h1 : m * N * N * K * M ≤ m * cBl M N K := by
    have a1 := le_cS M 6 7 15
    have a2 := le_cE M 6 7 15 7 K
    have a3 := le_cR M N K
    have a4 := le_cBl M (K := K) hN
    have b1 : K * M ≤ cE M 6 7 15 7 K := (Nat.mul_le_mul_left K a1).trans a2
    have b2 : N * (K * M) ≤ cR M N K := (Nat.mul_le_mul_left N b1).trans a3
    have b3 : N * (N * (K * M)) ≤ cBl M N K := (Nat.mul_le_mul_left N b2).trans a4
    calc m * N * N * K * M = m * (N * (N * (K * M))) := by ring
      _ ≤ m * cBl M N K := Nat.mul_le_mul_left m b3
  have h2 := le_lp m (2 * M + 4 + cBl M N K)
  have h3 : m * cBl M N K ≤ m * (2 * M + 4 + cBl M N K) := Nat.mul_le_mul_left _ (by omega)
  unfold cT cMain cBls
  omega

theorem cT_le {m N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    cT M m N K ≤ 1000 * (m * N * N * K + 1) * (M + 1) := by
  have hBl := cBl_le M hN hK
  have hE := cE_le M (cS_le_1 M) (by norm_num : 1 ≤ 7) hK
  set X := M + 1 with hX
  set P := m * N * N * K with hP
  have hNK : 1 ≤ N * K := Nat.mul_pos hN hK
  have hNNK : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hN hN) hK
  -- the ring elements
  have hA : cBls M m N K ≤ 230 * (P + 1) * X := by
    unfold cBls
    have h1 := lp_le m (2 * M + 4 + cBl M N K)
    have h2 : m * (2 * M + 4 + cBl M N K) ≤ m * (4 * X + 222 * (N * N * K * X)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : m * X ≤ P * X := Nat.mul_le_mul_right _ (by rw [hP]; nlinarith)
    have h4 : m * (N * N * K * X) = P * X := by rw [hP]; ring
    nlinarith
  -- the values
  have hB : cBp M m N K ≤ 230 * (P + 1) * X := by
    unfold cBp
    have h1 := lp_le N (2 * M + 4 + cE M 0 1 3 1 K)
    have h2 : N * (2 * M + 4 + cE M 0 1 3 1 K) ≤ N * (4 * X + 185 * (K * X)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : N * (4 * X + 185 * (K * X)) ≤ 189 * (N * K * X) := by nlinarith
    set Y := lp N (2 * M + 4 + cE M 0 1 3 1 K)
    have hY : Y ≤ 189 * (N * K * X) + 1 := by omega
    have h6 := lp_le m (2 * M + 4 + (2 * M + 3 + (1 + Y)))
    have h7 : m * (2 * M + 4 + (2 * M + 3 + (1 + Y))) ≤ m * (9 * X + 189 * (N * K * X)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h8 : m * X ≤ P * X := Nat.mul_le_mul_right _ (by rw [hP]; nlinarith)
    have h9 : m * (N * K * X) ≤ P * X := by
      rw [hP, show m * N * N * K * X = m * (N * K * X) * N by ring]; exact Nat.le_mul_of_pos_right _ hN
    nlinarith
  -- the preparation
  have hC : cPf M m N K ≤ 100 * (P + 1) * X := by
    unfold cPf
    set Z := lp K (2 * M + 4 + 2 * (2 * M + 5))
    have hZ : Z ≤ K * (14 * X) + 1 := by
      have := lp_le K (2 * M + 4 + 2 * (2 * M + 5))
      have : K * (2 * M + 4 + 2 * (2 * M + 5)) ≤ K * (14 * X) := Nat.mul_le_mul_left _ (by omega)
      omega
    set Y := lp N (2 * M + 4 + (2 * M + 3 + (1 + Z)))
    have hY : Y ≤ 30 * (N * K * X) + 1 := by
      have := lp_le N (2 * M + 4 + (2 * M + 3 + (1 + Z)))
      have : N * (2 * M + 4 + (2 * M + 3 + (1 + Z))) ≤ N * (9 * X + K * (14 * X)) :=
        Nat.mul_le_mul_left _ (by omega)
      have : N * (9 * X + K * (14 * X)) ≤ 23 * (N * K * X) := by nlinarith
      omega
    have h6 := lp_le m (2 * M + 4 + (2 * M + 3 + (1 + Y)))
    have h7 : m * (2 * M + 4 + (2 * M + 3 + (1 + Y))) ≤ m * (9 * X + 30 * (N * K * X)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h8 : m * X ≤ P * X := Nat.mul_le_mul_right _ (by rw [hP]; nlinarith)
    have h9 : m * (N * K * X) ≤ P * X := by
      rw [hP, show m * N * N * K * X = m * (N * K * X) * N by ring]; exact Nat.le_mul_of_pos_right _ hN
    nlinarith
  unfold cT cMain
  nlinarith

end Bounds

/-! ### Length bounds of the preparation -/

section PrefillLen

variable (cl ur un uk : List Bool) {M : ℕ} (hcl : cl.length ≤ M) (hur : ur.length ≤ M)
  (hun : un.length ≤ M) (huk : uk.length ≤ M)
include hcl hur hun huk

theorem maxLen_Pf {oa ob ck cw cb : List Bool} (h1 : oa.length ≤ M) (h2 : ob.length ≤ M)
    (h3 : ck.length ≤ M) (h4 : cw.length ≤ M) (h5 : cb.length ≤ M) :
    maxLen (Pf cl ur un uk oa ob ck cw cb) ≤ M :=
  maxLen_ofList_le (by simp; omega)

theorem maxLe_pfK (x : List Bool × List Bool) (cw cb : List Bool)
    (h1 : x.1.length + uk.length ≤ M) (h2 : x.2.length + uk.length ≤ M) (hcw : cw.length ≤ M)
    (hcb : cb.length ≤ M) : MaxLe M pfK (Pf cl ur un uk x.1 x.2 uk cw cb) := by
  refine maxLe_loopS 11 (.seq (.prim (.snoc 4 false)) (.prim (.snoc 5 false)))
    (fun (y : List Bool × List Bool) ck => Pf cl ur un uk y.1 y.2 ck cw cb) (app 1)
    (fun y ck => by simp only [tailAt_Pf]; rfl)
    (fun y ck => by simp only [Pf, app]; pass1lsimp; simp) (fun y ck => rfl) x uk fun j hj => ?_
  simp only [app_iter, Nat.mul_one, app]
  have hd : (uk.drop j).length ≤ M := by simp; omega
  have hd' : (uk.drop (j + 1)).length ≤ M := by simp; omega
  refine ⟨maxLen_Pf cl ur un uk hcl hur hun huk (by simp; omega) (by simp; omega) hd hcw hcb,
    maxLen_Pf cl ur un uk hcl hur hun huk (by simp; omega) (by simp; omega) hd' hcw hcb, ?_⟩
  simp only [MaxLe]
  rw [Pf]
  pass1lsimp
  exact maxLen_ofList_le (by simp; omega)

theorem maxLe_pfN (x : List Bool × List Bool) (cb : List Bool)
    (h1 : x.1.length + un.length * uk.length ≤ M) (h2 : x.2.length + un.length * uk.length ≤ M)
    (hcb : cb.length ≤ M) : MaxLe M pfN (Pf cl ur un uk x.1 x.2 [] un cb) := by
  have e : ∀ (y : List Bool × List Bool) cw,
      run (cp 11 3) (Pf cl ur un uk y.1 y.2 [] cw cb) = Pf cl ur un uk y.1 y.2 uk cw cb := by
    intro y cw; simp only [Pf]; pass1lsimp
  refine maxLe_loopS 13 (.seq (cp 11 3) pfK)
    (fun (y : List Bool × List Bool) cw => Pf cl ur un uk y.1 y.2 [] cw cb) (app uk.length)
    (fun y cw => by simp only [tailAt_Pf]; rfl)
    (fun y cw => by rw [run_seq, e, run_pfK]) (fun y cw => rfl) x un fun j hj => ?_
  simp only [app_iter]
  have hjk : j * uk.length + uk.length ≤ un.length * uk.length := by
    have := Nat.mul_le_mul_right uk.length (show j + 1 ≤ un.length by omega); linarith
  have hd : (un.drop j).length ≤ M := by simp; omega
  have hd' : (un.drop (j + 1)).length ≤ M := by simp; omega
  refine ⟨maxLen_Pf cl ur un uk hcl hur hun huk (by simp [app]; omega) (by simp [app]; omega)
    (by simp) hd hcb, maxLen_Pf cl ur un uk hcl hur hun huk (by simp [app]; omega)
    (by simp [app]; omega) (by simp) hd' hcb, ?_⟩
  rw [e]
  exact maxLe_pfK cl ur un uk hcl hur hun huk _ _ _ (by simp [app]; omega) (by simp [app]; omega)
    hd' hcb

theorem maxLe_pfM (h : ur.length * (un.length * uk.length) ≤ M) :
    MaxLe M pfM (Pf cl ur un uk [] [] [] [] ur) := by
  have e : ∀ (y : List Bool × List Bool) cb,
      run (cp 13 2) (Pf cl ur un uk y.1 y.2 [] [] cb) = Pf cl ur un uk y.1 y.2 [] un cb := by
    intro y cb; simp only [Pf]; pass1lsimp
  refine maxLe_loopS 14 (.seq (cp 13 2) pfN)
    (fun (y : List Bool × List Bool) cb => Pf cl ur un uk y.1 y.2 [] [] cb)
    (app (un.length * uk.length)) (fun y cb => by simp only [tailAt_Pf]; rfl)
    (fun y cb => by rw [run_seq, e, run_pfN]) (fun y cb => rfl) ([], []) ur fun j hj => ?_
  simp only [app_iter]
  have hjk : j * (un.length * uk.length) + un.length * uk.length ≤
      ur.length * (un.length * uk.length) := by
    have := Nat.mul_le_mul_right (un.length * uk.length) (show j + 1 ≤ ur.length by omega)
    linarith
  have hd : (ur.drop j).length ≤ M := by simp; omega
  have hd' : (ur.drop (j + 1)).length ≤ M := by simp; omega
  refine ⟨maxLen_Pf cl ur un uk hcl hur hun huk (by simp [app]; omega) (by simp [app]; omega)
    (by simp) (by simp) hd, maxLen_Pf cl ur un uk hcl hur hun huk (by simp [app]; omega)
    (by simp [app]; omega) (by simp) (by simp) hd', ?_⟩
  rw [e]
  exact maxLe_pfN cl ur un uk hcl hur hun huk _ _ (by simp [app]; omega) (by simp [app]; omega) hd'

theorem maxLe_prefill (h : ur.length * (un.length * uk.length) ≤ M) :
    MaxLe M prefill (Pf cl ur un uk [] [] [] [] []) := by
  have e : run (cp 14 1) (Pf cl ur un uk [] [] [] [] []) = Pf cl ur un uk [] [] [] [] ur := by
    simp only [Pf]; pass1lsimp
  rw [prefill_eq]
  refine ⟨maxLen_Pf cl ur un uk hcl hur hun huk (by simp) (by simp) (by simp) (by simp) (by simp),
    ?_⟩
  rw [e]
  refine ⟨maxLe_pfM cl ur un uk hcl hur hun huk h, ?_⟩
  have := run_pfM cl ur un uk ([], [])
  simp only at this
  rw [this]
  exact maxLen_Pf cl ur un uk hcl hur hun huk (by simp [app]; omega) (by simp [app]; omega)
    (by simp) (by simp) (by simp)

end PrefillLen

end Pass1

end SigabaNeo.ComponentMachines.RingParser

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open Pass1

theorem pass1_store (s : Store 16) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = []) :
    s = Pf (s 0) (s 1) (s 2) (s 3) [] [] [] [] [] := by
  have h4 := hs 4 (by decide); have h5 := hs 5 (by decide); have h6 := hs 6 (by decide)
  have h7 := hs 7 (by decide); have h8 := hs 8 (by decide); have h9 := hs 9 (by decide)
  have h10 := hs 10 (by decide); have h11 := hs 11 (by decide); have h12 := hs 12 (by decide)
  have h13 := hs 13 (by decide); have h14 := hs 14 (by decide); have h15 := hs 15 (by decide)
  funext i
  fin_cases i <;> simp [Pf, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- **The result of pass 1**: tapes `4` and `5` receive the outputs of the read pass `p1`; every
other tape is unchanged (the scratch tapes are blank again). -/
theorem run_pass1 {m N K : ℕ} (s : Store 16) (hm : (s 1).length = m) (hN : (s 2).length = N)
    (hK : (s 3).length = K) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = []) :
    run pass1 s = Function.update (Function.update s 4
      ((p1 m N K (s 0)).1.map List.flatten).flatten) 5 (p1 m N K (s 0)).2.flatten := by
  subst hm hN hK
  conv_lhs => rw [pass1_store s hs]
  simp only [pass1, seqs, run_seq, run_prefill, run_main, cleanup]
  simp only [St]
  pass1lsimp
  have h4 := hs 4 (by decide); have h5 := hs 5 (by decide); have h6 := hs 6 (by decide)
  have h7 := hs 7 (by decide); have h8 := hs 8 (by decide); have h9 := hs 9 (by decide)
  have h10 := hs 10 (by decide); have h11 := hs 11 (by decide); have h12 := hs 12 (by decide)
  have h13 := hs 13 (by decide); have h14 := hs 14 (by decide); have h15 := hs 15 (by decide)
  funext i
  fin_cases i <;> simp [h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem wf_pass1 : pass1.WF := wf_of_wfB rfl

theorem coinFree_pass1 : pass1.CoinFree := rfl

theorem noGrow_pass1_main : (Prog.seq main cleanup).NoGrow := rfl

theorem obl_pass1 : pass1.Obl := by
  simp only [pass1, prefill, main, cleanup, blocks, block, row, entry, slot, bpass, seqs]
  oblTac

/-- **No word of pass 1 is longer than `M`** when `M ≥ maxLen s + m N K + 1`. -/
theorem maxLe_pass1 {m N K M : ℕ} (s : Store 16) (hm : (s 1).length = m) (hN : (s 2).length = N)
    (hK : (s 3).length = K) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = [])
    (hM : maxLen s + m * N * K + 1 ≤ M) : MaxLe M pass1 s := by
  have l0 := length_le_maxLen s 0
  have l1 := length_le_maxLen s 1
  have l2 := length_le_maxLen s 2
  have l3 := length_le_maxLen s 3
  subst hm hN hK
  rw [pass1_store s hs]
  refine ⟨maxLe_prefill _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by rw [← Nat.mul_assoc]; omega), ?_⟩
  rw [run_prefill]
  refine maxLe_of_noGrow _ noGrow_pass1_main _ (maxLen_ofList_le ?_)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    List.length_replicate, List.length_nil, List.length_cons]
  omega

/-- **The charged time of pass 1**, exactly. -/
theorem cnt_pass1 {m N K : ℕ} (M : ℕ) (s : Store 16) (hm : (s 1).length = m)
    (hN : (s 2).length = N) (hK : (s 3).length = K) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = []) :
    cnt M pass1 s = cT M m N K := by
  subst hm hN hK
  conv_lhs => rw [pass1_store s hs]
  simp only [pass1, seqs, cnt_seq', run_prefill, cnt_prefill, cnt_main, cleanup, cnt_prim',
    Prim.pad, cT]
  ring

/-- **Lower bound on the charged time of pass 1.** -/
theorem cnt_pass1_ge {m N K : ℕ} (M : ℕ) (s : Store 16) (hm : (s 1).length = m)
    (hN : (s 2).length = N) (hK : (s 3).length = K) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = [])
    (hN1 : 1 ≤ N) : m * N * N * K * M ≤ cnt M pass1 s := by
  rw [cnt_pass1 M s hm hN hK hs]; exact le_cT M hN1

/-- **Upper bound on the charged time of pass 1.** -/
theorem cnt_pass1_le {m N K : ℕ} (M : ℕ) (s : Store 16) (hm : (s 1).length = m)
    (hN : (s 2).length = N) (hK : (s 3).length = K) (hs : ∀ i : Fin 16, 4 ≤ i.val → s i = [])
    (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) : cnt M pass1 s ≤ 1000 * (m * N * N * K + 1) * (M + 1) := by
  rw [cnt_pass1 M s hm hN hK hs]; exact cT_le M hN1 hK1

end SigabaNeo.ComponentMachines.RingParser
