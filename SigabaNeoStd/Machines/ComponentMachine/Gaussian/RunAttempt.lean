import SigabaNeoStd.Machines.ComponentMachine.Gaussian.RunTest

/-!
# Running one attempt of the Gaussian sampler machine
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-! ### Reading the proposal -/

theorem run_readA (s : Store 40) (K x : ℕ) (hK : 1 ≤ K) (h8 : s 8 = false :: rp true K)
    (h9 : s 9 = rp false (K + 1)) (h14 : s 14 = []) (h19 : s 19 = []) (h31 : s 31 = [])
    (h20 : s 20 = rp true (2 * x)) (h22 : s 22 = rp true (Dyadic.magnitudeBits x))
    (h24 : s 24 = rp false (2 * x + 1)) (hc : 1 + Dyadic.magnitudeBits x ≤ (s 11).length) :
    run readA s = Function.update (Function.update (Function.update (Function.update s 15
      ((s 11).take 1)) 32 (false :: (s 11).tail.take (2 * x))) 13
        (Circuit.Component.bitsBE (K + 1)
          (bitsVal ((s 11).tail.take (Dyadic.magnitudeBits x)) % (2 ^ K - 1)))) 11
            ((s 11).tail.drop (Dyadic.magnitudeBits x)) := by
  have hmb : 2 * x ≤ Dyadic.magnitudeBits x := by simp [Dyadic.magnitudeBits]
  have key : run readA s = run (.loop 31 (hornerStepG 13 11 8 14))
      (run (.seq (.prim (.clear 19)) (.seq (.prim (.copy 13 9)) (.prim (.copy 31 22))))
        (run (shiftL 31 32 19) (run (.seq (.prim (.pop 11 15)) (.seq (.prim (.copy 19 11))
          (.seq (.prim (.copy 32 24)) (.prim (.copy 31 20))))) s))) := rfl
  obtain ⟨S1, hS1⟩ : ∃ S1 : Store 40, S1 = Function.update (Function.update (Function.update
    (Function.update s 11 (s 11).tail) 15 ((s 11).take 1)) 19 (s 11).tail) 32
      (rp false (2 * x + 1)) := ⟨_, rfl⟩
  have e1 : run (.seq (.prim (.pop 11 15)) (.seq (.prim (.copy 19 11))
      (.seq (.prim (.copy 32 24)) (.prim (.copy 31 20))))) s =
        Function.update S1 31 (rp true (2 * x)) := by
    simp [hS1, h24, h20]
  have e2 := run_shiftL_take (C := 31) (O := 32) (Y := 19) (by decide) (by decide) (by decide)
    S1 (rp true (2 * x)) (by simp [hS1]; omega)
  rw [show S1 32 = rp false (2 * x + 1) by simp [hS1], show S1 19 = (s 11).tail by simp [hS1],
    List.length_replicate, zero_append_drop] at e2
  obtain ⟨S2, hS2⟩ : ∃ S2 : Store 40, S2 = Function.update (Function.update (Function.update
    (Function.update (Function.update S1 32 (false :: (s 11).tail.take (2 * x))) 19
      ((s 11).tail.drop (2 * x))) 31 []) 19 []) 13 (rp false (K + 1)) := ⟨_, rfl⟩
  have e3 : run (.seq (.prim (.clear 19)) (.seq (.prim (.copy 13 9)) (.prim (.copy 31 22))))
      (Function.update (Function.update (Function.update S1 32
        (false :: (s 11).tail.take (2 * x))) 19 ((s 11).tail.drop (2 * x))) 31 []) =
          Function.update S2 31 (rp true (Dyadic.magnitudeBits x)) := by
    simp [hS2, hS1, h9, h22]
  have e4 := run_hornerLoop (r := 13) (src := 11) (q := 8) (c := 14) (C := 31) hK (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) S2 (by simp [hS2, hS1, h8]) (by simp [hS2, hS1, h14])
    (by simp [hS2]) (rp true (Dyadic.magnitudeBits x)) (by simp [hS2, hS1]; omega)
  rw [show S2 11 = (s 11).tail by simp [hS2, hS1], List.length_replicate] at e4
  rw [key, e1, e2, e3, e4, hS2, hS1]
  funext i
  fin_cases i <;> simp [Function.update_apply, h19, h31]

/-! ### The tests -/

theorem run_testsA (s : Store 40) (x m : ℕ) (h6 : s 6 = rp true x) (h26 : s 26 = [true])
    (h25 : s 25 = true :: rp false (2 * x)) (h21 : s 21 = rp true (4 * x))
    (h24 : s 24 = rp false (2 * x + 1)) (h20 : s 20 = rp true (2 * x)) (h29 : s 29 = [])
    (h30 : s 30 = []) (h31 : s 31 = []) (h33 : s 33 = []) (h34 : s 34 = []) (h35 : s 35 = [])
    (h36 : s 36 = []) (h37 : s 37 = []) (h32l : (s 32).length = 2 * x + 1)
    (h32 : bitsVal (s 32) = m) (hc : x * Dyadic.testBits x ≤ (s 11).length) :
    run testsA s = Function.update (Function.update s 11 ((s 11).drop (x * Dyadic.testBits x)))
      38 [Dyadic.tests x m x (s 11)] := by
  have key : run testsA s = run (.loop 29 testBody)
      (run (.seq (.prim (.copy 38 26)) (.prim (.copy 29 6))) s) := rfl
  have e1 : run (.seq (.prim (.copy 38 26)) (.prim (.copy 29 6))) s =
      Function.update (GE s ⟨true, s 11⟩) 29 (rp true x) := by
    simp only [run_seq, run_copy, GE]
    funext i
    fin_cases i <;> simp [Function.update_apply, h26, h6]
  rw [key, e1, run_testLoop s x m _ h26 h25 h21 h24 h20 h30 h31 h33 h34 h35 h36 h37 h32l h32
    _ (by simpa using hc), stepE_iter]
  simp only [GE, List.length_replicate, Bool.true_and]
  funext i
  fin_cases i <;> simp [Function.update_apply, h29]

/-! ### The selection -/

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by
  cases l <;> rfl

theorem run_selectA (s : Store 40) (K : ℕ) (hK : 1 ≤ K) (b : Bool) (r v : ℕ) (ok found : Bool)
    (h27l : (s 27).length = K + 1) (h27 : bitsVal (s 27) = 2 ^ K - 2)
    (h13 : s 13 = Circuit.Component.bitsBE (K + 1) r) (hr : r < 2 ^ K - 1)
    (h15 : hd (s 15) = b) (h38 : s 38 = [ok]) (h39 : s 39 = [found])
    (h12 : s 12 = Circuit.Component.bitsBE (K + 1) v) :
    run selectA s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s 12
        (Circuit.Component.bitsBE (K + 1)
          (if (ok && !found) = true then (if b = true then 2 ^ K - 1 - 1 - r else r) else v)))
        39 [found || ok]) 15 []) 32 []) 13 []) 38 []) 17 []) 18 [] := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have hv13 : bitsVal (s 13) = r := by
    rw [h13, bitsVal_bitsBE, Nat.mod_eq_of_lt (by omega)]
  have hl13 : (s 13).length = K + 1 := by rw [h13]; simp
  set d := (carryOp subBit (s 27) (s 13)).2 with hd'
  have hdl : d.length = K + 1 := by simp [hd', h27l]
  have hdv : bitsVal d = 2 ^ K - 1 - 1 - r := by
    rw [hd', bitsVal_carryOp_sub_of_le (by rw [h27l, hl13]) (by rw [hv13, h27]; omega), hv13, h27]
    omega
  have hd2 : d = Circuit.Component.bitsBE (K + 1) (2 ^ K - 1 - 1 - r) := eq_bitsBE hdl hdv
  have key : run selectA s = run commitA (run negA s) := rfl
  have e0 : run negA s = Function.update s 17 d := by
    rw [hd', negA]
    funext i
    by_cases hi : i = 17
    · subst hi; simp [run_prim, Prim.apply]
    · simp [run_prim, Prim.apply, hi]
  have hw : (if (ok && !found) = true then (if b = true then d else s 13) else s 12) =
      Circuit.Component.bitsBE (K + 1)
        (if (ok && !found) = true then (if b = true then 2 ^ K - 1 - 1 - r else r) else v) := by
    cases ok <;> cases found <;> cases b <;> simp [hd2, h13, h12]
  rw [key, e0]
  simp only [commitA, run_seq, run_copy, run_clear]
  rw [run_selF 15 13 17 _ (by simp [hdl, hl13])]
  rw [run_andNotF 18 39 _ ok (by simp [h38])]
  rw [run_selF 18 12 13 _ (by simp [h12, hl13, hdl]; split_ifs <;> simp [hdl, hl13])]
  rw [run_orF 39 38 _ found (by simp [h39])]
  rw [← hw]
  funext i
  by_cases hi : i = 12
  · subst hi
    simp [Function.update_apply, h15, h38, h39]
  · fin_cases i <;> first
      | exact absurd rfl hi
      | simp [Function.update_apply, h15, h38, h39]

/-! ### One attempt -/

/-- The stores of the attempts of a coefficient. -/
def GA (K : ℕ) (t : Store 40) (σ : ASt) : Store 40 :=
  Function.update (Function.update (Function.update t 11 σ.cs) 12
    (Circuit.Component.bitsBE (K + 1) σ.val)) 39 [σ.found]

theorem okA_eq (x : ℕ) (cs : List Bool) :
    okA x cs = Dyadic.tests x (bitsVal (cs.tail.take (2 * x))) x
      (cs.tail.drop (Dyadic.magnitudeBits x)) := by
  have hmb : 2 * x ≤ Dyadic.magnitudeBits x := by simp [Dyadic.magnitudeBits]
  rw [okA, List.take_take, Nat.min_eq_left hmb, ← List.drop_one, List.drop_drop]

theorem tail_drop_drop (l : List Bool) (a b : ℕ) :
    (l.tail.drop a).drop b = l.drop (1 + a + b) := by
  rw [← List.drop_one, List.drop_drop, List.drop_drop, Nat.add_assoc]

/-- The constants and blank tapes that an attempt needs. -/
structure AttemptStore (K x : ℕ) (t : Store 40) : Prop where
  h6 : t 6 = rp true x
  h8 : t 8 = false :: rp true K
  h9 : t 9 = rp false (K + 1)
  h20 : t 20 = rp true (2 * x)
  h21 : t 21 = rp true (4 * x)
  h22 : t 22 = rp true (Dyadic.magnitudeBits x)
  h24 : t 24 = rp false (2 * x + 1)
  h25 : t 25 = true :: rp false (2 * x)
  h26 : t 26 = [true]
  h27l : (t 27).length = K + 1
  h27 : bitsVal (t 27) = 2 ^ K - 2
  h13 : t 13 = []
  h14 : t 14 = []
  h15 : t 15 = []
  h17 : t 17 = []
  h18 : t 18 = []
  h19 : t 19 = []
  h29 : t 29 = []
  h30 : t 30 = []
  h31 : t 31 = []
  h32 : t 32 = []
  h33 : t 33 = []
  h34 : t 34 = []
  h35 : t 35 = []
  h36 : t 36 = []
  h37 : t 37 = []
  h38 : t 38 = []

theorem attempt_step {K x : ℕ} (hK : 1 ≤ K) (t : Store 40) (H : AttemptStore K x t) (σ : ASt)
    (hc : Dyadic.attemptBits x ≤ σ.cs.length) (w : List Bool) :
    run attemptBody (Function.update (GA K t σ) 28 w) =
      Function.update (GA K t (stepA K x σ)) 28 w := by
  obtain ⟨h6, h8, h9, h20, h21, h22, h24, h25, h26, h27l, h27, h13, h14, h15, h17, h18, h19, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := H
  have hab : Dyadic.attemptBits x =
      1 + Dyadic.magnitudeBits x + x * Dyadic.testBits x := rfl
  have hmb : 2 * x ≤ Dyadic.magnitudeBits x := by simp [Dyadic.magnitudeBits]
  have key : run attemptBody (Function.update (GA K t σ) 28 w) =
      run selectA (run testsA (run readA (Function.update (GA K t σ) 28 w))) := rfl
  have hq1 : 1 ≤ 2 ^ K - 1 := by
    have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega
  rw [key, run_readA (Function.update (GA K t σ) 28 w) K x hK (by simp [GA, h8])
    (by simp [GA, h9]) (by simp [GA, h14]) (by simp [GA, h19]) (by simp [GA, h31])
    (by simp [GA, h20]) (by simp [GA, h22]) (by simp [GA, h24]) (by simp [GA]; omega)]
  rw [run_testsA _ x _ (h32 := rfl)]
  rotate_left
  · simp [GA, h6]
  · simp [GA, h26]
  · simp [GA, h25]
  · simp [GA, h21]
  · simp [GA, h24]
  · simp [GA, h20]
  · simp [GA, h29]
  · simp [GA, h30]
  · simp [GA, h31]
  · simp [GA, h33]
  · simp [GA, h34]
  · simp [GA, h35]
  · simp [GA, h36]
  · simp [GA, h37]
  · simp [GA]; omega
  · simp [GA]; omega
  rw [run_selectA _ K hK (hd σ.cs)
    (bitsVal (σ.cs.tail.take (Dyadic.magnitudeBits x)) % (2 ^ K - 1)) σ.val _ σ.found
    (h38 := Function.update_self _ _ _)]
  rotate_left
  · simp [GA, h27l]
  · simp [GA, h27]
  · simp [GA]
  · exact Nat.mod_lt _ (by omega)
  · simp [GA, hd_take_one]
  · simp [GA]
  · simp [GA]
  simp only [GA, stepA, candN, okA_eq]
  funext i
  fin_cases i <;>
    simp [Function.update_apply, h13, h15, h17, h18, h32, h38, tail_drop_drop, hab] <;> omega

theorem run_attemptLoop {K x : ℕ} (hK : 1 ≤ K) (t : Store 40) (H : AttemptStore K x t)
    (σ : ASt) (w : List Bool) (hc : w.length * Dyadic.attemptBits x ≤ σ.cs.length) :
    run (.loop 28 attemptBody) (Function.update (GA K t σ) 28 w) =
      Function.update (GA K t ((stepA K x)^[w.length] σ)) 28 [] := by
  refine run_stage 28 _ (fun j => GA K t ((stepA K x)^[j] σ)) w fun j hj v => ?_
  have hj' := Nat.mul_le_mul_right (Dyadic.attemptBits x) (show j + 1 ≤ w.length by omega)
  rw [Nat.add_mul, one_mul] at hj'
  rw [Function.iterate_succ_apply']
  exact attempt_step hK t H _ (by rw [stepA_iter_cs, List.length_drop]; omega) v

/-! ### One coefficient -/

/-- **The coefficient program**: it consumes the coins of one coefficient and leaves its value
modulo `2^K − 1` in the register. -/
theorem run_innerG {K x : ℕ} (hK : 1 ≤ K) (t : Store 40) (H : AttemptStore K x t)
    (h23 : t 23 = rp true (8 * x * x)) (h12 : t 12 = rp false (K + 1)) (h28 : t 28 = [])
    (h39 : t 39 = []) (hc : Dyadic.tapeBits x ≤ (t 11).length) :
    run innerG t = Function.update (Function.update t 11 ((t 11).drop (Dyadic.tapeBits x))) 12
      (Circuit.Component.bitsBE (K + 1) (gaussN K x (t 11))) := by
  have key : run innerG t = run (.prim (.clear 39)) (run (.loop 28 attemptBody)
      (run (.seq (.prim (.copy 39 26)) (.seq (setZero 39) (.prim (.copy 28 23)))) t)) := rfl
  have e1 : run (.seq (.prim (.copy 39 26)) (.seq (setZero 39) (.prim (.copy 28 23)))) t =
      Function.update (GA K t ⟨false, 0, t 11⟩) 28 (rp true (8 * x * x)) := by
    simp only [run_seq, run_copy, run_setZero, GA]
    funext i
    fin_cases i <;> simp [Function.update_apply, H.h26, h23, h12, bitsBE_zero]
  rw [key, e1, run_attemptLoop hK t H _ _ (by simpa [Dyadic.tapeBits] using hc), run_clear]
  have ev := stepA_iter_val hK x (rp true (8 * x * x)).length ⟨false, 0, t 11⟩ (fun _ => rfl)
  have ec := stepA_iter_cs K x (rp true (8 * x * x)).length ⟨false, 0, t 11⟩
  simp only [List.length_replicate] at ev ec
  simp only [GA, List.length_replicate, ev, ec]
  funext i
  fin_cases i <;> simp [Function.update_apply, h28, h39, gaussN, Dyadic.readTape, Dyadic.tapeBits]

end SigabaNeo.ComponentMachines.Gaussian
