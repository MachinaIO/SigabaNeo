import PE.ExpLUT.Impl.RingInBoxProg

/-!
# The run of the `InBox` program

The stores of the phases (`SA`), the run of each phase, and the run of the whole program
(`run_prog`): for `n, N, K ≥ 1` it leaves the flag `⋀_x ¬ (tw B C K < absW x)` on tape `0` and
every other tape blank.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.ExpLUTRing
open SigabaNeo.ComponentMachines.ExpLUTBox SigabaNeo.ComponentMachines.ExpLUTWords Cslib Turing

namespace InBoxTM

/-! ### Loops of one primitive -/

theorem iterate_tail' : ∀ (n : ℕ) (l : List Bool), (List.tail)^[n] l = l.drop n
  | 0, l => by simp
  | n + 1, l => by rw [Function.iterate_succ_apply', iterate_tail' n l, List.tail_drop]

theorem iterate_nil' (l : List Bool) : ∀ n : ℕ,
    (fun _ : List Bool => ([] : List Bool))^[n] l = if n = 0 then l else []
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply']; simp

theorem run_loop_tail (c x : Fin 22) (hcx : c ≠ x) (s : Tape.Store 22) :
    run (.loop c (.prim (.tail x))) s =
      Function.update (Function.update s c []) x ((s x).drop (s c).length) := by
  rw [run_loop_one c x _ List.tail hcx (fun _ => rfl), iterate_tail']

theorem run_loop_clear (c x : Fin 22) (hcx : c ≠ x) (s : Tape.Store 22) :
    run (.loop c (.prim (.clear x))) s =
      Function.update (Function.update s c []) x (if (s c).length = 0 then s x else []) := by
  rw [run_loop_one c x _ (fun _ => []) hcx (fun _ => rfl), iterate_nil']

/-! ### Stores -/

/-- The parameter words and the input word. -/
structure Bs where
  (a0 a1 a2 a3 a4 a5 : List Bool)

namespace Bs
variable (B : Bs)
abbrev n : ℕ := bitsVal B.a0
abbrev N : ℕ := bitsVal B.a1
abbrev K : ℕ := bitsVal B.a2
abbrev bB : ℕ := bitsVal B.a3
abbrev bC : ℕ := bitsVal B.a4
end Bs

abbrev S0 (B : Bs) : Tape.Store 22 := ofList [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5]

/-- The stores after `units`. -/
def SA (B : Bs) (l7 l8 l15 l16 l17 l18 l19 l20 l21 : List Bool) : Tape.Store 22 :=
  ofList [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, [], l7, l8, ones B.K, ones B.bB, ones B.bC, [],
    ones B.N, ones (B.n * B.N), l15, l16, l17, l18, l19, l20, l21]

theorem run_units (B : Bs) : run units (S0 B) = SA B [] [] [] [] [] [] [] [] [] := by
  simp only [units, run_seq]
  rw [run_unaryB (src := 2) (rem := 6) (cnt := 7) (dst := 9) (tmp := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 3) (rem := 6) (cnt := 7) (dst := 10) (tmp := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 4) (rem := 6) (cnt := 7) (dst := 11) (tmp := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 0) (rem := 6) (cnt := 7) (dst := 12) (tmp := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 1) (rem := 6) (cnt := 7) (dst := 13) (tmp := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [ExpLUTArith.run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ rfl]
  funext t; fin_cases t <;> simp [SA]

/-! ### The threshold -/

/-- The stages of the threshold loop. -/
def G (B : Bs) (j : ℕ) : Tape.Store 22 :=
  SA B [] [] (ones (B.bB - 1 - B.bC)) (ones (B.bB - 1 - j)) (ones (B.bC + 1 - j)) (tw B.bB B.bC j)
    [] [] []

theorem run_thrPre (B : Bs) :
    run thrPre (SA B [] [] [] [] [] [] [] [] []) = Function.update (G B 0) 7 (ones B.K) := by
  simp only [thrPre, run_seq, run_prim]
  rw [run_loop_tail 8 15 (by decide)]
  funext t; fin_cases t <;> simp [SA, G, Prim.apply, List.tail_replicate, List.drop_replicate,
    List.replicate_succ', tw]

theorem tbody_step (B : Bs) (j : ℕ) (w : List Bool) :
    run tbody (Function.update (G B j) 7 w) = Function.update (G B (j + 1)) 7 w := by
  have e15 : (Function.update (G B j) 7 w) 15 = ones (B.bB - 1 - B.bC) := by simp [G, SA]
  have e16 : (Function.update (G B j) 7 w) 16 = ones (B.bB - 1 - j) := by simp [G, SA]
  have e17 : (Function.update (G B j) 7 w) 17 = ones (B.bC + 1 - j) := by simp [G, SA]
  have key : run tsel (Function.update (G B j) 7 w) =
      Function.update (Function.update (G B j) 7 w) 18 (tbit B.bB B.bC j :: tw B.bB B.bC j) := by
    simp only [tsel, run_ifBlank, e15, e16, e17]
    by_cases hg : B.bC < B.bB - 1
    · rw [if_neg (by simp; omega)]
      by_cases hj : j < B.bB - 1
      · rw [if_neg (by simp; omega)]
        by_cases hCj : B.bC < j
        · rw [if_pos (by simp; omega), run_prim]
          funext t; fin_cases t <;> simp [Prim.apply, G, SA, tbit, hg, hj, show j ≠ B.bC by omega]
        · rw [if_neg (by simp; omega)]
          simp only [teq, run_seq, run_prim, run_ifBlank]
          by_cases hjC : j = B.bC
          · rw [if_pos (by simp [Prim.apply, G, SA, List.tail_replicate]; omega)]
            funext t; fin_cases t <;> simp [Prim.apply, G, SA, tbit, hg, hj, hjC]
          · rw [if_neg (by simp [Prim.apply, G, SA, List.tail_replicate]; omega)]
            funext t; fin_cases t <;> simp [Prim.apply, G, SA, tbit, hg, hj, hjC]
      · rw [if_pos (by simp; omega), run_prim]
        funext t; fin_cases t <;> simp [Prim.apply, G, SA, tbit, hj]
    · rw [if_pos (by simp; omega), run_prim]
      funext t; fin_cases t <;> simp [Prim.apply, G, SA, tbit, hg]
  have h16 : (ones (B.bB - 1 - j)).tail = ones (B.bB - 1 - (j + 1)) := by
    rw [List.tail_replicate]; congr 1
  have h17 : (ones (B.bC + 1 - j)).tail = ones (B.bC + 1 - (j + 1)) := by
    rw [List.tail_replicate]; congr 1
  simp only [tbody, run_seq, key, run_prim]
  funext t; fin_cases t <;> simp [Prim.apply, G, SA, tw, h16, h17]

theorem run_tloop (B : Bs) :
    run (.loop 7 tbody) (Function.update (G B 0) 7 (ones B.K)) =
      Function.update (G B B.K) 7 [] := by
  have := ExpLUTSamp.run_stage 7 tbody (G B) (ones B.K) fun j _ w => tbody_step B j w
  rwa [List.length_replicate] at this

theorem run_thr (B : Bs) :
    run thr (SA B [] [] [] [] [] [] [] [] []) = SA B [] [] [] [] [] (tw B.bB B.bC B.K) [] [] [] := by
  rw [thr, run_seq, run_thrPre, run_seq, run_tloop]
  funext t; fin_cases t <;> simp [thrPost, run_seq, run_prim, Prim.apply, G, SA]

theorem run_partA (B : Bs) :
    run partA (S0 B) = SA B [] [] [] [] [] (tw B.bB B.bC B.K) B.a5 (ones B.K) [true] := by
  rw [partA, run_seq, run_units, run_seq, run_thr]
  funext t; fin_cases t <;> simp [init, run_seq, run_prim, Prim.apply, SA]

/-! ### The rounds -/

/-- The test of one coefficient. -/
def okF (B : Bs) (x : ℕ) : Bool :=
  !decide (bitsVal (tw B.bB B.bC B.K) < bitsVal (absW (Component.bitsBE B.K x)))

/-- The stages of the rounds. -/
def Gb (B : Bs) (xs : List ℕ) (j : ℕ) : Tape.Store 22 :=
  SA B [] [] [] [] [] (tw B.bB B.bC B.K) (B.a5.drop (j * B.K)) (ones B.K) [(xs.take j).all (okF B)]

theorem flatMap_drop (w : ℕ) : ∀ (x : List ℕ) (k : ℕ),
    (x.drop k).flatMap (Component.bitsBE w) = (x.flatMap (Component.bitsBE w)).drop (k * w)
  | [], k => by simp
  | a :: x, 0 => by simp
  | a :: x, k + 1 => by
    rw [List.drop_succ_cons, flatMap_drop w x k, List.flatMap_cons, List.drop_append]
    have h1 : List.drop ((k + 1) * w) (Component.bitsBE w a) = [] :=
      List.drop_eq_nil_of_le (by rw [Component.length_bitsBE]; nlinarith)
    rw [h1, List.nil_append, Component.length_bitsBE,
      show (k + 1) * w - w = k * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

theorem drop_split (K : ℕ) (xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    (xs.flatMap (Component.bitsBE K)).drop (j * K) =
      Component.bitsBE K xs[j] ++ (xs.flatMap (Component.bitsBE K)).drop ((j + 1) * K) := by
  rw [← flatMap_drop, ← flatMap_drop, List.drop_eq_getElem_cons hj, List.flatMap_cons]

theorem acc_step (B : Bs) (b : Bool) (x : ℕ) :
    (carryOp ExpLUTWords.andNotOp [b]
      (carryOp ltOp (tw B.bB B.bC B.K) (absW (Component.bitsBE B.K x))).2).2 = [b && okF B x] := by
  rcases Nat.eq_zero_or_pos B.K with h0 | hK
  · have e1 : Component.bitsBE B.K x = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Component.length_bitsBE, h0])
    have e2 : tw B.bB B.bC B.K = [] := by rw [h0]; rfl
    simp [okF, e1, e2, absW, carryOp, ExpLUTWords.andNotOp, hd]
  rw [carryOp_one]
  have h := hd_carryOp_ltOp (a := tw B.bB B.bC B.K) (b := absW (Component.bitsBE B.K x))
    (by simp) (by intro h; have := congrArg List.length h; simp at this; omega)
  simp only [hd, List.headD_eq_head?_getD] at h
  simp [ExpLUTWords.andNotOp, okF, h]

theorem cbody_step (B : Bs) (xs : List ℕ) (hX : B.a5 = xs.flatMap (Component.bitsBE B.K))
    (j : ℕ) (hj : j < xs.length) (w : List Bool) :
    run cbody (Function.update (Gb B xs j) 17 w) = Function.update (Gb B xs (j + 1)) 17 w := by
  have hd := drop_split B.K xs j hj
  rw [← hX] at hd
  have hl : (ones B.K).length ≤ (B.a5.drop (j * B.K)).length := by
    rw [hd]; simp
  have hacc := acc_step B ((xs.take j).all (okF B)) xs[j]
  simp only [absW] at hacc
  have htake : (xs.take (j + 1)).all (okF B) = ((xs.take j).all (okF B) && okF B xs[j]) := by
    rw [List.take_succ, List.all_append, List.getElem?_eq_getElem hj]; simp
  simp only [cbody, cmpP, idleP, run_seq, run_prim]
  rw [run_loop_tail 16 19 (by decide)]
  simp only [run_condCarry]
  rw [run_loop_clear 16 15 (by decide), run_loop_clear 16 15 (by decide)]
  funext t; fin_cases t <;> simp [Prim.apply, Gb, SA, hd, carryOp_takeOp'_take, carryOp_notOp,
    carryOp_keepOp, htake, hacc]

theorem run_partB (B : Bs) (xs : List ℕ) (hX : B.a5 = xs.flatMap (Component.bitsBE B.K))
    (hxs : xs.length = B.n * B.N) :
    run partB (SA B [] [] [] [] [] (tw B.bB B.bC B.K) B.a5 (ones B.K) [true]) =
      SA B [] [] [] [] [] (tw B.bB B.bC B.K) [] (ones B.K) [xs.all (okF B)] := by
  have e : run (.prim (.copy 17 14)) (SA B [] [] [] [] [] (tw B.bB B.bC B.K) B.a5 (ones B.K) [true])
      = Function.update (Gb B xs 0) 17 (ones (B.n * B.N)) := by
    funext t; fin_cases t <;> simp [run_prim, Prim.apply, Gb, SA]
  have h := ExpLUTSamp.run_stage 17 cbody (Gb B xs) (ones (B.n * B.N))
    fun j hj w => cbody_step B xs hX j (by simp at hj; omega) w
  rw [partB, run_seq, e, h, List.length_replicate]
  have hl : B.a5.length = B.n * B.N * B.K := by
    rw [hX, List.length_flatMap]; simp [Component.length_bitsBE, List.sum_replicate, hxs]
  funext t; fin_cases t <;> simp [Gb, SA, ← hxs]
  rw [hl, hxs]

theorem run_finC (B : Bs) (y : List Bool) :
    run finC (SA B [] [] [] [] [] (tw B.bB B.bC B.K) [] (ones B.K) y) = ofList [y] := by
  funext t; fin_cases t <;> simp [finC, line, run_seq, run_prim, Prim.apply, SA]

/-- **The run of the program.** -/
theorem run_prog (B : Bs) (xs : List ℕ) (hX : B.a5 = xs.flatMap (Component.bitsBE B.K))
    (hxs : xs.length = B.n * B.N) :
    run prog (S0 B) = ofList [[xs.all (okF B)]] := by
  rw [prog, run_seq, pAB, run_seq, run_partA, run_partB B xs hX hxs, run_finC]

end InBoxTM

end AdvancedCryptography.ExpLUT.Arch
