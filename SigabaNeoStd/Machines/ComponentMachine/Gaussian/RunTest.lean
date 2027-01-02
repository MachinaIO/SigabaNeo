import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Prog
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Spec

/-!
# Running one exponential test of the Gaussian sampler machine
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-- Equality of two stores of forty tapes, tape by tape. -/
macro "tapes" : tactic => `(tactic| (funext x; fin_cases x <;> simp_all [Function.update_apply]))

theorem run_cmpW (b : Fin 40) (hb : b = 32 ∨ b = 33) (s : Store 40) (h : ℕ) (a : Bool)
    (h24 : s 24 = rp false (h + 1)) (h20 : s 20 = rp true h) (h31 : s 31 = []) (h35 : s 35 = [])
    (h36 : s 36 = [a]) (hl : (s b).length = h + 1) (h11 : h ≤ (s 11).length) :
    run (cmpW b) s = Function.update (Function.update (Function.update s 34
      (false :: (s 11).take h)) 11 ((s 11).drop h)) 36
        [a && decide (bitsVal ((s 11).take h) < bitsVal (s b))] := by
  have e1 : run (.seq (.prim (.copy 34 24)) (.prim (.copy 31 20))) s =
      Function.update (Function.update s 34 (rp false (h + 1))) 31 (rp true h) := by
    simp [h24, h20]
  have e2 := run_shiftL_take (C := 31) (O := 34) (Y := 11) (by decide) (by decide) (by decide)
    (Function.update s 34 (rp false (h + 1))) (rp true h) (by simpa using h11)
  simp only [Function.update_self, Function.update_of_ne (show (11 : Fin 40) ≠ 34 by decide),
    List.length_replicate, zero_append_drop] at e2
  have e3 : run (cmpW b) s = run (.seq (.prim (.copy 35 34)) (.seq (.prim (.carry ltOp 35 b))
      (.seq (andF 36 35) (.prim (.clear 35)))))
        (run (shiftL 31 34 11) (run (.seq (.prim (.copy 34 24)) (.prim (.copy 31 20))) s)) := rfl
  rw [e3, e1, e2]
  set w := false :: (s 11).take h with hw
  have hwl : w.length = (s b).length := by simp [hw, hl]; omega
  have hlt := hd_ltOp hwl (by simp [hw])
  rw [hw, bitsVal_cons_false, ← hw] at hlt
  rcases hb with rfl | rfl
  · simp only [run_seq, run_copy, run_prim, Prim.apply, run_clear]
    rw [run_andF 36 35 _ a (by simp [h36])]
    simp [hlt]
    tapes
  · simp only [run_seq, run_copy, run_prim, Prim.apply, run_clear]
    rw [run_andF 36 35 _ a (by simp [h36])]
    simp [hlt]
    tapes

/-! ### One triple -/

/-- The stores of a running test. -/
def GT (t : Store 40) (σ : TSt) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update t 11 σ.cs) 36 [σ.act]) 37
    [σ.res]) 33 σ.prev

theorem triple_step (t : Store 40) (h m : ℕ) (σ : TSt) (h24 : t 24 = rp false (h + 1))
    (h20 : t 20 = rp true h) (h31 : t 31 = []) (h34 : t 34 = []) (h35 : t 35 = [])
    (h32l : (t 32).length = h + 1) (h32 : bitsVal (t 32) = m) (hp : σ.prev.length = h + 1)
    (hc : h + h + h ≤ σ.cs.length) (w : List Bool) :
    run tripleBody (Function.update (GT t σ) 30 w) =
      Function.update (GT t (stepT h m σ)) 30 w := by
  simp only [tripleBody, run_seq]
  rw [run_cmpW 32 (Or.inl rfl) (Function.update (GT t σ) 30 w) h σ.act]
  rotate_left
  · simp [GT, h24]
  · simp [GT, h20]
  · simp [GT, h31]
  · simp [GT, h35]
  · simp [GT]
  · simp [GT, h32l]
  · simp [GT]; omega
  rw [run_cmpW 32 (Or.inl rfl) _ h _ (h36 := Function.update_self _ _ _)]
  rotate_left
  · simp [GT, h24]
  · simp [GT, h20]
  · simp [GT, h31]
  · simp [GT, h35]
  · simp [GT, h32l]
  · simp [GT]; omega
  rw [run_cmpW 33 (Or.inr rfl) _ h _ (h36 := Function.update_self _ _ _)]
  rotate_left
  · simp [GT, h24]
  · simp [GT, h20]
  · simp [GT, h31]
  · simp [GT, h35]
  · simp [GT, hp]
  · simp [GT]; omega
  rw [run_copy, run_xorF 37 36 _ σ.res (by simp [GT]), run_clear]
  simp only [GT, stepT]
  funext x
  fin_cases x <;> simp [Function.update_apply, h34, h35, h31, h32, List.drop_drop]

theorem run_tripleLoop (t : Store 40) (h m : ℕ) (σ : TSt) (h24 : t 24 = rp false (h + 1))
    (h20 : t 20 = rp true h) (h31 : t 31 = []) (h34 : t 34 = []) (h35 : t 35 = [])
    (h32l : (t 32).length = h + 1) (h32 : bitsVal (t 32) = m) (hp : σ.prev.length = h + 1)
    (w : List Bool) (hc : w.length * (h + h + h) ≤ σ.cs.length) :
    run (.loop 30 tripleBody) (Function.update (GT t σ) 30 w) =
      Function.update (GT t ((stepT h m)^[w.length] σ)) 30 [] := by
  refine run_stage 30 _ (fun j => GT t ((stepT h m)^[j] σ)) w fun j hj v => ?_
  have hj' := Nat.mul_le_mul_right (h + h + h) (show j + 1 ≤ w.length by omega)
  rw [Nat.add_mul, one_mul] at hj'
  rw [Function.iterate_succ_apply']
  exact triple_step t h m _ h24 h20 h31 h34 h35 h32l h32
    (stepT_iter_prev h m j σ hp (by omega))
    (by rw [stepT_iter_cs, List.length_drop]; omega) v

/-! ### One test -/

theorem bitsVal_rp_false (h : ℕ) : bitsVal (rp false h) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [rp, List.replicate_succ, bitsVal_cons_false]; exact ih

theorem bitsVal_one_zeros (h : ℕ) : bitsVal (true :: rp false h) = 2 ^ h := by
  rw [bitsVal, bitsVal_rp_false]; simp

/-- The stores of the tests of an attempt. -/
def GE (t : Store 40) (σ : ESt) : Store 40 :=
  Function.update (Function.update t 11 σ.cs) 38 [σ.ok]

theorem test_step (t : Store 40) (x m : ℕ) (σ : ESt) (h26 : t 26 = [true])
    (h25 : t 25 = true :: rp false (2 * x)) (h21 : t 21 = rp true (4 * x))
    (h24 : t 24 = rp false (2 * x + 1)) (h20 : t 20 = rp true (2 * x)) (h30 : t 30 = [])
    (h31 : t 31 = []) (h33 : t 33 = []) (h34 : t 34 = []) (h35 : t 35 = []) (h36 : t 36 = [])
    (h37 : t 37 = []) (h32l : (t 32).length = 2 * x + 1) (h32 : bitsVal (t 32) = m)
    (hc : Dyadic.testBits x ≤ σ.cs.length) (w : List Bool) :
    run testBody (Function.update (GE t σ) 29 w) =
      Function.update (GE t (stepE x m σ)) 29 w := by
  set s0 := Function.update (GE t σ) 29 w with hs0
  have key : run testBody s0 = run (.seq (andF 38 37) (.seq (.prim (.clear 36))
      (.seq (.prim (.clear 37)) (.prim (.clear 33))))) (run (.loop 30 tripleBody)
        (run (.seq (.prim (.copy 36 26)) (.seq (.prim (.copy 37 26)) (.seq (.prim (.copy 33 25))
          (.prim (.copy 30 21))))) s0)) := rfl
  have e : run (.seq (.prim (.copy 36 26)) (.seq (.prim (.copy 37 26)) (.seq (.prim (.copy 33 25))
      (.prim (.copy 30 21))))) s0 = Function.update (GT s0 ⟨true, true, true :: rp false (2 * x),
        σ.cs⟩) 30 (rp true (4 * x)) := by
    simp only [run_seq, run_copy, GT, hs0, GE]
    funext i
    fin_cases i <;> simp [Function.update_apply, h26, h25, h21]
  have hc' : (rp true (4 * x)).length * (2 * x + 2 * x + 2 * x) ≤ σ.cs.length := by
    simpa [Dyadic.testBits, Dyadic.tripleBits] using hc
  rw [key, e, run_tripleLoop s0 (2 * x) m _ (by simp [hs0, GE, h24]) (by simp [hs0, GE, h20])
    (by simp [hs0, GE, h31]) (by simp [hs0, GE, h34]) (by simp [hs0, GE, h35])
    (by simp [hs0, GE, h32l]) (by simp [hs0, GE, h32]) (by simp) _ hc']
  set τ := (stepT (2 * x) m)^[(rp true (4 * x)).length]
    ⟨true, true, true :: rp false (2 * x), σ.cs⟩ with hτ
  have ecs : τ.cs = σ.cs.drop (Dyadic.testBits x) := by
    rw [hτ, stepT_iter_cs]; simp [Dyadic.testBits, Dyadic.tripleBits]
  have eres : τ.res = Dyadic.evenRun (2 * x) m (4 * x) (2 ^ (2 * x)) σ.cs := by
    rw [hτ, stepT_iter_res]; simp [bitsVal_one_zeros]
  simp only [run_seq, run_clear]
  rw [run_andF 38 37 _ σ.ok (by simp [GT, hs0, GE])]
  simp only [GT, hs0, GE, stepE]
  funext i
  fin_cases i <;> simp [Function.update_apply, h30, h33, h36, h37, ecs, eres]

theorem run_testLoop (t : Store 40) (x m : ℕ) (σ : ESt) (h26 : t 26 = [true])
    (h25 : t 25 = true :: rp false (2 * x)) (h21 : t 21 = rp true (4 * x))
    (h24 : t 24 = rp false (2 * x + 1)) (h20 : t 20 = rp true (2 * x)) (h30 : t 30 = [])
    (h31 : t 31 = []) (h33 : t 33 = []) (h34 : t 34 = []) (h35 : t 35 = []) (h36 : t 36 = [])
    (h37 : t 37 = []) (h32l : (t 32).length = 2 * x + 1) (h32 : bitsVal (t 32) = m)
    (w : List Bool) (hc : w.length * Dyadic.testBits x ≤ σ.cs.length) :
    run (.loop 29 testBody) (Function.update (GE t σ) 29 w) =
      Function.update (GE t ((stepE x m)^[w.length] σ)) 29 [] := by
  refine run_stage 29 _ (fun j => GE t ((stepE x m)^[j] σ)) w fun j hj v => ?_
  have hj' := Nat.mul_le_mul_right (Dyadic.testBits x) (show j + 1 ≤ w.length by omega)
  rw [Nat.add_mul, one_mul] at hj'
  rw [Function.iterate_succ_apply']
  exact test_step t x m _ h26 h25 h21 h24 h20 h30 h31 h33 h34 h35 h36 h37 h32l h32
    (by rw [stepE_iter, List.length_drop]; omega) v

end SigabaNeo.ComponentMachines.Gaussian
