import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Prog

/-!
# The check pass: semantics of the chunk block

`run_chunk`: the block `chunk g b O L` performs one step `chk n L` of the model on the cursor
(tape `9`) and the flag `BAD` (tape `10`), leaving its scratch tapes blank. Also the semantics of
`templates` and of the bit step `bitB`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- The store with the cursor state `e` written on tapes `9` (cursor) and `10` (`BAD`). -/
def setES (s : Store 35) (e : ES) : Store 35 :=
  Function.update (Function.update s 10 [e.bad]) 9 e.c

@[simp] theorem setES_9 (s : Store 35) (e : ES) : setES s e 9 = e.c := by simp [setES]
@[simp] theorem setES_10 (s : Store 35) (e : ES) : setES s e 10 = [e.bad] := by simp [setES]
theorem setES_of_ne (s : Store 35) (e : ES) {t : Fin 35} (h9 : t ≠ 9) (h10 : t ≠ 10) :
    setES s e t = s t := by simp [setES, h9, h10]

theorem update_setES (s : Store 35) (e : ES) {t : Fin 35} (h9 : t ≠ 9) (h10 : t ≠ 10)
    (v : List Bool) : Function.update (setES s e) t v = setES (Function.update s t v) e := by
  simp only [setES]
  rw [Function.update_comm (Ne.symm h9), Function.update_comm (Ne.symm h10)]

theorem setES_setES (s : Store 35) (e e' : ES) : setES (setES s e) e' = setES s e' := by
  funext t; simp only [setES, Function.update_apply]; split_ifs <;> rfl

/-- The chunk instances of the pass. -/
def chunkInst : List (Fin 35 × Fin 35 × Fin 35 × ℕ) :=
  [(24, 23, 16, 8), (24, 23, 14, 2), (17, 18, 15, 4), (17, 18, 14, 2), (17, 18, 13, 1)]

theorem carryOp_one' (f : DigitOp) (x : Bool) (ys : List Bool) :
    (carryOp f [x] ys).2 = [(f x (hd ys) false).1] := rfl

/-- **One chunk.** -/
theorem run_chunk {g b O : Fin 35} {L : ℕ} (hm : (g, b, O, L) ∈ chunkInst) (n : ℕ)
    (s : Store 35) (gv bv : Bool) (e : ES) (h25 : s 25 = []) (h26 : s 26 = []) (h27 : s 27 = [])
    (h28 : s 28 = []) (hO : s O = ones (2 * L)) (h12 : s 12 = ones n) (hg : s g = [gv])
    (hb : s b = [bv]) :
    run (chunk g b O L) (setES s e) = setES s (chk n L gv bv e) := by
  simp only [chunkInst, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp (config := {decide := true}) only [setES, chunk, run_seq, run_push,
      run_prim, Prim.apply, run_repP_condPush (by decide : (24 : Fin 35) ≠ 9),
      run_repP_condPush (by decide : (17 : Fin 35) ≠ 9), Function.update_apply,
      h25, h26, h27, h28, hO, h12, hg, hb, carryOp_takeOp']
    funext t
    simp only [chk]
    fin_cases t <;> simp [h25, h26, h27, h28, carryOp_one', andOp, notAndOp, orOp]

end Pass2

end SigabaNeo.ComponentMachines.RingParser
