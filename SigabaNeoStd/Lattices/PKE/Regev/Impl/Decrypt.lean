import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Circuit.Ops.ArithBlocks

/-!
# `Decrypt` on column primitives

`Decrypt⟨n, w⟩` outputs bit `w - 1` of `v - Σ_j s_j u_j + ⌊2^w / 4⌋ mod 2^w`. On sixteen tapes
(`0` `n`, `1` `w`, `2` `s`, `3` `u`, `4` `v`, then scratch tapes) the program

1. writes the word `01` on tape `15` and `1^n` on tape `7` from the binary `n` (`unaryB`);
2. sets the accumulator (tape `9`) to `v` and copies `s`, `u` and `1^n` to the tapes `13`, `14`, `8`;
3. for each `j < n` (a loop on tape `8`): reads `s_j` and `u_j` into registers of width `w` (the
   tapes `11`, `12`, by `carry takeOp'` against a copy of `v`), multiplies them modulo `2^w` by
   Horner's rule over the bits of `s_j` (tape `10`: double, then add `u_j` or the same sweep with
   `keepOp`), subtracts the product from the accumulator, and drops the `w` bits of `s_j` and
   `u_j`;
4. adds `⌊2^w / 4⌋` (the register `010…0`, read from the word `01`), reads the first bit of the
   accumulator into a word of one bit (`0` when `w = 0`), moves it to tape `0` and clears every
   other tape.

The only data-dependent branch is the balanced branch on the bits of `s_j`. Until the last moves
the tapes `0` (`n`) and `5` (a blank scratch tape) are public; the last moves are oblivious. The
time depends only on `n` and `w`: `Θ((n w + n + 1) S)` steps for
`S = n w + n + w + ⌈log₂ n⌉ + ⌈log₂ w⌉ + 1`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.ArithTM

namespace DecryptTM

/-! ### The program -/

/-- The word `01` on tape `15`, `1^n` on tape `7`. -/
def setup : Prog 16 := .seq (.prim (.cons 15 true)) (.seq (.prim (.cons 15 false)) (unaryB 0 5 6 7 8))

/-- The accumulator `v`, copies of `s`, `u`, `1^n`. -/
def init : Prog 16 :=
  seqs (.prim (.copy 9 4)) [.prim (.copy 13 2), .prim (.copy 14 3), .prim (.copy 8 7)]

/-- Read `s_j`, `u_j`; the product register `0^w`; the Horner counter. -/
def pre : Prog 16 :=
  seqs (.prim (.copy 11 4)) [.prim (.carry takeOp' 11 13), .prim (.copy 12 4),
    .prim (.carry takeOp' 12 14), .prim (.copy 10 4), .prim (.carry zeroOp 10 10),
    .prim (.copy 6 11)]

/-- One step of Horner's rule: `p := 2 p + x₀ y`, drop the bit `x₀`. -/
def hb : Prog 16 :=
  seqs (.prim (.carry addBit 10 10))
    [.ifBit 11 (.prim (.carry addBit 10 12)) (.prim (.carry keepOp 10 12)), .prim (.tail 11)]

/-- The product `s_j u_j mod 2^w`. -/
def horner : Prog 16 := .loop 6 hb

/-- Subtract the product; the counter for dropping the element. -/
def mid : Prog 16 := .seq (.prim (.carry subBit 9 10)) (.prim (.copy 6 4))

/-- Drop the `w` bits of `s_j` and `u_j`. -/
def adv : Prog 16 := .loop 6 (.seq (.prim (.tail 13)) (.prim (.tail 14)))

/-- Clear the registers. -/
def post : Prog 16 := seqs (.prim (.clear 11)) [.prim (.clear 12), .prim (.clear 10)]

/-- One term: `acc := acc - s_j u_j`. -/
def body : Prog 16 := .seq pre (.seq horner (.seq mid (.seq adv post)))

/-- The loop over the terms. -/
def main : Prog 16 := .loop 8 body

/-- Add `⌊2^w / 4⌋`; the first bit of the accumulator on tape `15`. -/
def finA : Prog 16 :=
  seqs (.prim (.copy 10 4)) [.prim (.carry takeOp' 10 15), .prim (.carry addBit 9 10),
    .prim (.tail 15), .prim (.carry takeOp' 15 9)]

/-- Clear the tapes `1 … 15`. -/
def clears : List (Prog 16) :=
  [.prim (.clear 1), .prim (.clear 2), .prim (.clear 3), .prim (.clear 4), .prim (.clear 5),
    .prim (.clear 6), .prim (.clear 7), .prim (.clear 8), .prim (.clear 9), .prim (.clear 10),
    .prim (.clear 11), .prim (.clear 12), .prim (.clear 13), .prim (.clear 14), .prim (.clear 15)]

/-- Move the result to tape `0`, clear the rest. -/
def finB : Prog 16 := seqs (.prim (.copy 0 15)) clears

/-- Everything but the last moves. -/
def partA : Prog 16 := .seq setup (.seq init (.seq main finA))

/-- The program. -/
def prog : Prog 16 := .seq partA finB

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

/-- The public tapes of the first part: `n` and a blank scratch tape. -/
def P : Finset (Fin 16) := {0, 5}

theorem crossOK_branch :
    CrossOK P (.prim (.carry addBit 10 12)) (.prim (.carry keepOp 10 12)) :=
  crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl (by simp [P, Prog.Preserves, Prim.writes])
    (by simp [P, Prog.Preserves, Prim.writes])

theorem obp_hb : ObP P hb := by
  unfold hb
  simp only [seqs]
  exact .seq (.prim' (by decide)) (.seq (.ifBitX _ (.prim' (by decide)) (.prim' (by decide))
    crossOK_branch) (.prim' (by decide)))

theorem obp_partA : ObP P partA := by
  refine .seq (.seq (.prim' (by decide)) (.seq (.prim' (by decide))
    (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)))) ?_
  refine .seq (by unfold init; simp only [seqs]; obp_tac) (.seq (.loop _ ?_)
    (by unfold finA; simp only [seqs]; obp_tac))
  exact .seq (by unfold pre; simp only [seqs]; obp_tac) (.seq (.loop _ obp_hb)
    (.seq (by unfold mid; obp_tac) (.seq (by unfold adv; obp_tac)
      (by unfold post; simp only [seqs]; obp_tac))))

theorem obp_finB : ObP ∅ finB := by
  unfold finB clears; simp only [seqs]; obp_tac

/-! ### Stores -/

theorem update_ofList' (l : List (List Bool)) (j : Fin 16) (v : List Bool)
    (h : j.val < l.length) :
    Function.update (ofList l : Tape.Store 16) j v = ofList (l.set j.val v) :=
  update_ofList l j v h

/-- The store with sixteen given words. -/
abbrev S16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Bool) : Tape.Store 16 :=
  ofList [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]

/-- One step of Horner's rule on words. -/
def hstep (y p : List Bool) (b : Bool) : List Bool :=
  if b then (carryOp addBit (carryOp addBit p p).2 y).2
  else (carryOp keepOp (carryOp addBit p p).2 y).2

/-- Horner's rule over the bits `bs`, from the register `p`. -/
def hor (y : List Bool) : List Bool → List Bool → List Bool
  | p, [] => p
  | p, b :: bs => hor y (hstep y p b) bs

theorem iterate_hor (y : List Bool) :
    ∀ (xs p : List Bool), (fun a : List Bool × List Bool => (hstep y a.1 (hd a.2), a.2.tail))^[xs.length]
      (p, xs) = (hor y p xs, [])
  | [], p => rfl
  | b :: bs, p => by
    rw [List.length_cons, Function.iterate_succ_apply]
    exact iterate_hor y bs (hstep y p b)

theorem run_horner (X : Tape.Store 16) (h : (X 6).length = (X 11).length) :
    run horner X = Function.update (Function.update (Function.update X 10
      (hor (X 12) (X 10) (X 11))) 11 []) 6 [] := by
  have key := run_loop_of_step (σ := List Bool × List Bool) 6 hb
    (fun a => Function.update (Function.update X 10 a.1) 11 a.2)
    (fun a => (hstep (X 12) a.1 (hd a.2), a.2.tail)) (fun a w => by
      funext t
      simp only [hb, seqs, run_seq, run_prim, Prim.apply, run_ifBit]
      by_cases hx : hd a.2 = true
      · by_cases h6 : t = 6
        · subst h6; simp [hx]
        · by_cases h10 : t = 10
          · subst h10; simp [hstep, hx]
          · by_cases h11 : t = 11
            · subst h11; simp [hx]
            · simp [h6, h10, h11, hx]
      · by_cases h6 : t = 6
        · subst h6; simp [hx]
        · by_cases h10 : t = 10
          · subst h10; simp [hstep, hx]
          · by_cases h11 : t = 11
            · subst h11; simp [hx]
            · simp [h6, h10, h11, hx]) (X 6) (X 10, X 11)
  have e : Function.update (Function.update (Function.update X 10 (X 10)) 11 (X 11)) 6 (X 6) = X := by
    simp
  simp only at key
  rw [e, h, iterate_hor] at key
  exact key

theorem run_adv (X : Tape.Store 16) :
    run adv X = Function.update (Function.update (Function.update X 13
      ((X 13).drop (X 6).length)) 14 ((X 14).drop (X 6).length)) 6 [] := by
  have key := run_loop_of_step (σ := ℕ) 6 (.seq (.prim (.tail 13)) (.prim (.tail 14)))
    (fun j => Function.update (Function.update X 13 ((X 13).drop j)) 14 ((X 14).drop j)) (· + 1)
    (fun a w => by
      funext t
      by_cases h6 : t = 6
      · subst h6; simp [run_prim, Prim.apply]
      · by_cases h13 : t = 13
        · subst h13; simp [run_prim, Prim.apply, List.tail_drop]
        · by_cases h14 : t = 14
          · subst h14; simp [run_prim, Prim.apply, List.tail_drop]
          · simp [run_prim, Prim.apply, h6, h13, h14]) (X 6) 0
  simp only [List.drop_zero, Function.update_eq_self, iterate_add_one, Nat.zero_add] at key
  exact key

/-- The accumulator after `j` terms. -/
def accD (w : ℕ) (ss uu vv : List Bool) : ℕ → List Bool
  | 0 => vv
  | j + 1 => (carryOp subBit (accD w ss uu vv j)
      (hor (ext w (uu.drop (j * w))) (List.replicate w false) (ext w (ss.drop (j * w))))).2

theorem length_accD (w : ℕ) (ss uu vv : List Bool) : ∀ j,
    (accD w ss uu vv j).length = vv.length
  | 0 => rfl
  | j + 1 => by simp [accD, length_accD w ss uu vv j]

/-- The word `01`. -/
abbrev K : List Bool := [false, true]

/-- The store before the round `j` of the main loop (the counter aside). -/
abbrev G (A B ss uu vv : List Bool) (j : ℕ) : Tape.Store 16 :=
  S16 A B ss uu vv [] [] (List.replicate (bitsVal A) true) [] (accD vv.length ss uu vv j) [] [] []
    (ss.drop (j * vv.length)) (uu.drop (j * vv.length)) K

theorem length_hstep (y p : List Bool) (b : Bool) : (hstep y p b).length = p.length := by
  unfold hstep; split_ifs <;> simp

theorem run_pre (A B ss uu vv : List Bool) (j : ℕ) (c : List Bool) :
    run pre (Function.update (G A B ss uu vv j) 8 c) =
      S16 A B ss uu vv [] (ext vv.length (ss.drop (j * vv.length)))
        (List.replicate (bitsVal A) true) c (accD vv.length ss uu vv j)
        (List.replicate vv.length false) (ext vv.length (ss.drop (j * vv.length)))
        (ext vv.length (uu.drop (j * vv.length))) (ss.drop (j * vv.length))
        (uu.drop (j * vv.length)) K := by
  simp only [G, S16, pre, seqs, run_seq, run_prim, Prim.apply]
  simp (disch := simp) [update_ofList', carryOp_takeOp'_eq, carryOp_zeroOp_snd]

theorem run_horner' (a0 a1 a2 a3 a4 a7 a8 a9 p x y a13 a14 a15 : List Bool)
    (h : x.length = x.length) :
    run horner (S16 a0 a1 a2 a3 a4 [] x a7 a8 a9 p x y a13 a14 a15) =
      S16 a0 a1 a2 a3 a4 [] [] a7 a8 a9 (hor y p x) [] y a13 a14 a15 := by
  rw [run_horner _ (by simp)]
  simp (disch := simp) [update_ofList']

theorem run_rest (a0 a1 a2 a3 a4 a7 a8 a9 p y a13 a14 a15 : List Bool) :
    run (.seq mid (.seq adv post)) (S16 a0 a1 a2 a3 a4 [] [] a7 a8 a9 p [] y a13 a14 a15) =
      S16 a0 a1 a2 a3 a4 [] [] a7 a8 (carryOp subBit a9 p).2 [] [] []
        (a13.drop a4.length) (a14.drop a4.length) a15 := by
  simp only [mid, run_seq, run_prim, Prim.apply]
  simp (disch := simp) only [update_ofList', ofList_apply]
  rw [run_adv]
  simp (disch := simp) [update_ofList', post, seqs, run_prim, Prim.apply]

theorem run_body (A B ss uu vv : List Bool) (j : ℕ) (c : List Bool) :
    run body (Function.update (G A B ss uu vv j) 8 c) =
      Function.update (G A B ss uu vv (j + 1)) 8 c := by
  have hds : (ss.drop (j * vv.length)).drop vv.length = ss.drop ((j + 1) * vv.length) := by
    rw [List.drop_drop, Nat.add_mul, Nat.one_mul]
  have hdu : (uu.drop (j * vv.length)).drop vv.length = uu.drop ((j + 1) * vv.length) := by
    rw [List.drop_drop, Nat.add_mul, Nat.one_mul]
  rw [body, run_seq, run_pre, run_seq, run_horner' _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl, run_rest, hds,
    hdu]
  simp (disch := simp) [update_ofList', accD]

/-- The result word. -/
def res (A ss uu vv : List Bool) : List Bool :=
  ext 1 (carryOp addBit (accD vv.length ss uu vv (bitsVal A)) (ext vv.length K)).2

theorem run_setup (A B ss uu vv : List Bool) :
    run setup (S16 A B ss uu vv [] [] [] [] [] [] [] [] [] [] []) =
      S16 A B ss uu vv [] [] (List.replicate (bitsVal A) true) [] [] [] [] [] [] [] K := by
  rw [setup, run_seq, run_seq]
  simp only [run_prim, Prim.apply]
  simp (disch := simp) only [update_ofList', ofList_apply]
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  simp (disch := simp) [update_ofList']

theorem run_init (A B ss uu vv : List Bool) :
    run init (S16 A B ss uu vv [] [] (List.replicate (bitsVal A) true) [] [] [] [] [] [] [] K) =
      Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true) := by
  simp (disch := simp) [init, update_ofList', accD, run_prim, Prim.apply]

theorem run_main (A B ss uu vv : List Bool) :
    run main (Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true)) =
      Function.update (G A B ss uu vv (bitsVal A)) 8 [] := by
  rw [main, run_loop_of_step 8 body (G A B ss uu vv) (· + 1) (run_body A B ss uu vv),
    iterate_add_one, Nat.zero_add, List.length_replicate]

theorem run_prog (A B ss uu vv : List Bool) :
    run prog (S16 A B ss uu vv [] [] [] [] [] [] [] [] [] [] []) = ofList [res A ss uu vv] := by
  rw [prog, run_seq, partA, run_seq, run_setup, run_seq, run_init, run_seq, run_main]
  simp (disch := simp) only [finA, finB, clears, seqs, run_seq, run_prim, Prim.apply, G, S16,
    update_ofList', ofList_apply]
  funext i
  fin_cases i <;> simp [carryOp_takeOp'_eq, length_accD, res]

/-! ### Correctness -/

theorem inputStore_eq (n w : ℕ) (s u vs : List ℕ) :
    Decrypt.inputStore 16 [n, w] [s, u, vs] =
      S16 (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size w) w) (s.flatMap (Component.bitsBE w))
        (u.flatMap (Component.bitsBE w)) (vs.flatMap (Component.bitsBE w)) [] [] [] [] [] [] [] [] [] [] [] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Decrypt, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Decrypt.Admissible ps xs) :
    ∃ n w s u v, ps = [n, w] ∧ xs = [s, u, [v]] ∧ s.length = n ∧ u.length = n := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [s, u, vs], _, _ =>
    simp only [Decrypt, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨hs, -⟩, ⟨hu, -⟩, ⟨hv, -⟩⟩ := hsh
    simp only [Component.env, Size.eval, List.lookup, List.zip_cons_cons, List.zip_nil_right] at hs hu hv
    match vs, hv with
    | [v], _ => exact ⟨n, w, s, u, v, rfl, rfl, by simpa using hs, by simpa using hu⟩

theorem mod_mul_add_mod (X c R N : ℕ) : (X % N * c + R) % N = (X * c + R) % N := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem bitsVal_hstep {w : ℕ} {y p : List Bool} (hp : p.length = w) (hy : y.length = w)
    (b : Bool) : bitsVal (hstep y p b) = (2 * bitsVal p + b.toNat * bitsVal y) % 2 ^ w := by
  have hd : bitsVal (carryOp addBit p p).2 = (2 * bitsVal p) % 2 ^ w := by
    rw [bitsVal_add _ _ rfl, hp, two_mul]
  cases b
  · simp [hstep, carryOp_keepOp, hd]
  · simp only [hstep, if_true]
    rw [bitsVal_add _ _ (by simp [hp, hy]), length_carryOp, hp, hd, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]
    simp

theorem hor_spec {w : ℕ} {y : List Bool} (hy : y.length = w) :
    ∀ (bs p : List Bool), p.length = w → (hor y p bs).length = w ∧
      bitsVal (hor y p bs) = (bitsVal p * 2 ^ bs.length + bitsVal bs * bitsVal y) % 2 ^ w
  | [], p, hp => by
    refine ⟨hp, ?_⟩
    rw [hor, ← hp]
    simp [Nat.mod_eq_of_lt (bitsVal_lt p)]
  | b :: bs, p, hp => by
    have hl : (hstep y p b).length = w := by rw [length_hstep, hp]
    obtain ⟨h1, h2⟩ := hor_spec hy bs (hstep y p b) hl
    refine ⟨h1, ?_⟩
    rw [hor, h2, bitsVal_hstep hp hy, mod_mul_add_mod]
    congr 1
    simp only [bitsVal, List.length_cons, pow_succ]
    ring

/-- The sum of the products. -/
abbrev dot (n : ℕ) (s u : List ℕ) : ℕ := sumRange n fun j => s.getD j 0 * u.getD j 0

theorem sumRange_succ (a : ℕ) (f : ℕ → ℕ) : sumRange (a + 1) f = sumRange a f + f a := by
  simp [sumRange, List.range_succ]

theorem accD_val {n w : ℕ} {s u : List ℕ} (hs : s.length = n) (hu : u.length = n) (v : ℕ) :
    ∀ j ≤ n, (bitsVal (accD w (s.flatMap (Component.bitsBE w)) (u.flatMap (Component.bitsBE w))
        (Component.bitsBE w v) j) : ℤ) = (((v % 2 ^ w : ℕ) : ℤ) - (dot j s u : ℤ)) % 2 ^ w
  | 0, _ => by
    simp only [accD, bitsVal_bitsBE, dot, sumRange, List.range_zero, List.map_nil,
      List.sum_nil, Nat.cast_zero, sub_zero]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Nat.mod_lt _ (by positivity))]
  | j + 1, hj => by
    have ih := accD_val (w := w) hs hu v j (by omega)
    have hw : (Component.bitsBE w v).length = w := Component.length_bitsBE w v
    simp only [accD]
    rw [ext_drop_flatMap (by omega), ext_drop_flatMap (by omega)]
    obtain ⟨hl, hv⟩ := hor_spec (Component.length_bitsBE w (u.getD j 0)) (Component.bitsBE w (s.getD j 0))
      (List.replicate w false) (by simp)
    rw [bitsVal_sub _ _ (by rw [hl, length_accD, hw]), length_accD, hw, ih, hv]
    simp only [bitsVal_replicate_false, zero_mul, zero_add, bitsVal_bitsBE, Component.length_bitsBE,
      ← Nat.mul_mod, dot, sumRange_succ]
    push_cast
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, sub_sub]
    exact ((Int.mod_modEq _ _).add_left _).sub_left _

theorem final_val (v S N q A : ℕ) (hN : 0 < N) (hA : (A : ℤ) = (((v % N : ℕ) : ℤ) - (S : ℤ)) % N) :
    (A + q) % N = (v + (N - S % N) + q) % N := by
  have hd : S % N ≤ N := (Nat.mod_lt _ hN).le
  zify [hd]
  rw [hA]
  have h1 : (((v % N : ℕ) : ℤ)) = (v : ℤ) % N := by push_cast; rfl
  rw [h1]
  have e1 : Int.ModEq N (((v : ℤ) % N - S) % N + q) (v - S + q) :=
    ((Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).sub_right _)).add_right _
  have e3 : Int.ModEq N ((N : ℤ) - (S : ℤ) % N) (0 - S) :=
    (Int.modEq_zero_iff_dvd.2 (dvd_refl _)).sub (Int.mod_modEq _ _)
  have e2 : Int.ModEq N ((v : ℤ) + (N - (S : ℤ) % N) + q) (v - S + q) := by
    have := (e3.add_left (v : ℤ)).add_right (q : ℤ)
    rwa [show (v : ℤ) + (0 - S) + q = v - S + q by ring] at this
  exact e1.trans e2.symm

theorem bitsVal_ext_K (w : ℕ) : bitsVal (ext w K) = 2 ^ w / 4 := by
  rcases w with _ | _ | k
  · rfl
  · rfl
  · rw [ext_cons_succ, ext_cons_succ, ext_nil, bitsVal_cons_false, bitsVal, bitsVal_replicate_false,
      List.length_replicate, show k + 1 + 1 = k + 2 by ring, pow_add]
    simp

theorem res_eq {n w : ℕ} {s u : List ℕ} (hs : s.length = n) (hu : u.length = n) (v : ℕ) :
    res (Component.bitsBE (Nat.size n) n) (s.flatMap (Component.bitsBE w)) (u.flatMap (Component.bitsBE w))
        ([v].flatMap (Component.bitsBE w)) =
      Component.bitsBE 1 (((v + (2 ^ w - dot n s u % 2 ^ w) + 2 ^ w / 4) % 2 ^ w).testBit (w - 1)).toNat := by
  rw [res, List.flatMap_singleton, bitsVal_bitsBE_size, Component.length_bitsBE]
  set acc := (carryOp addBit (accD w (s.flatMap (Component.bitsBE w)) (u.flatMap (Component.bitsBE w))
    (Component.bitsBE w v) n) (ext w K)).2
  have hl : acc.length = w := by simp [acc, length_accD]
  have hv : bitsVal acc = (v + (2 ^ w - dot n s u % 2 ^ w) + 2 ^ w / 4) % 2 ^ w := by
    simp only [acc]
    rw [bitsVal_add _ _ (by simp [length_accD, length_ext]), length_accD, Component.length_bitsBE,
      bitsVal_ext_K]
    exact final_val _ _ _ _ _ (by positivity) (accD_val hs hu v n le_rfl)
  rw [eq_bitsBE hl hv]
  rcases w with _ | k
  · simp [Component.bitsBE, ext, Nat.mod_one]
  · rw [Tape.bitsBE_succ, ext_cons_succ, show k + 1 - 1 = k by omega]
    cases (((v + (2 ^ (k + 1) - dot n s u % 2 ^ (k + 1)) + 2 ^ (k + 1) / 4) % 2 ^ (k + 1)).testBit k) <;>
      rfl

theorem implements :
    (toComponent (progM (relay Decrypt prog))).Implements Decrypt
      fun ps => exactTime (relay Decrypt prog) (canon Decrypt 16 ps) :=
  implements_of_time Decrypt prog wf coinFree (fun ps xs h =>
    time_lens_seq_of_obp obp_partA obp_finB (Finset.empty_subset _)
      (agree_canon Decrypt (P := P)
        (by intro i hi; simp [P] at hi; rcases hi with rfl | rfl <;> simp [ParamOrBlank, Decrypt])
        h))
    (fun _ => rfl) (by decide) fun ps xs h => by
    obtain ⟨n, w, s, u, v, rfl, rfl, hs, hu⟩ := admissible h
    rw [inputStore_eq, run_prog, res_eq hs hu v]
    funext i
    fin_cases i <;> simp [Component.outputStore0, Component.words, Decrypt, pt, Size.eval, par, port, elem, dot]

/-! ### Running time -/

theorem cnt_seq (M : ℕ) (p q : Prog 16) (t : Tape.Store 16) :
    cnt M (.seq p q) t = cnt M p t + cnt M q (run p t) := rfl

theorem cnt_prim (M : ℕ) (p : Prim 16) (t : Tape.Store 16) :
    cnt M (.prim p) t = 2 * (M + p.pad) + 3 := rfl

theorem exactTime_seq' (p q : Prog 16) (t : Tape.Store 16) :
    exactTime (.seq p q) t = exactTime p t + exactTime q (run p t) := rfl

theorem cnt_pre (M : ℕ) (t : Tape.Store 16) : cnt M pre t = 7 * (2 * M + 3) := by
  simp only [pre, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_hb (M : ℕ) (t : Tape.Store 16) : cnt M hb t = 6 * M + 10 := by
  simp only [hb, seqs, cnt, Prim.pad, ite_self]; ring

theorem cnt_mid (M : ℕ) (t : Tape.Store 16) : cnt M mid t = 2 * (2 * M + 3) := by
  simp only [mid, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_post (M : ℕ) (t : Tape.Store 16) : cnt M post t = 3 * (2 * M + 3) := by
  simp only [post, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_init (M : ℕ) (t : Tape.Store 16) : cnt M init t = 4 * (2 * M + 3) := by
  simp only [init, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_finA (M : ℕ) (t : Tape.Store 16) : cnt M finA t = 5 * (2 * M + 3) := by
  simp only [finA, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_finB (M : ℕ) (t : Tape.Store 16) : cnt M finB t = 16 * (2 * M + 3) := by
  simp only [finB, clears, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_horner_bounds (M : ℕ) (X : Tape.Store 16) :
    (X 6).length * (8 * M + 14) ≤ cnt M horner X ∧
      cnt M horner X ≤ 2 + (X 6).length * (8 * M + 14) := by
  have h := cnt_loop_uniform M 6 hb X (cnt_hb M)
  rwa [show 2 * M + 4 + (6 * M + 10) = 8 * M + 14 by ring] at h

theorem cnt_adv_bounds (M : ℕ) (X : Tape.Store 16) :
    (X 6).length * (6 * M + 10) ≤ cnt M adv X ∧
      cnt M adv X ≤ 2 + (X 6).length * (6 * M + 10) := by
  have h := cnt_loop_uniform M 6 (.seq (.prim (.tail 13)) (.prim (.tail 14))) X
    (R := 2 * (M + 0) + 3 + (2 * (M + 0) + 3)) fun _ => rfl
  rwa [show 2 * M + 4 + (2 * (M + 0) + 3 + (2 * (M + 0) + 3)) = 6 * M + 10 by ring] at h

theorem cnt_body_bounds (M : ℕ) (t : Tape.Store 16) :
    (t 4).length * (14 * M + 24) ≤ cnt M body t ∧
      cnt M body t ≤ 12 * (2 * M + 3) + 4 + (t 4).length * (14 * M + 24) := by
  have e1 : (run pre t 6).length = (t 4).length := by
    simp [pre, seqs, run_prim, Prim.apply, carryOp_takeOp'_eq, length_ext]
  have e4 : run horner (run pre t) 4 = t 4 := by
    rw [run_eq_of_preserves horner rfl (preserves_of_preservesB rfl),
      run_eq_of_preserves pre rfl (preserves_of_preservesB rfl)]
  have e2 : (run mid (run horner (run pre t)) 6).length = (t 4).length := by
    simp [mid, run_prim, Prim.apply, e4]
  have hh := cnt_horner_bounds M (run pre t)
  have ha := cnt_adv_bounds M (run mid (run horner (run pre t)))
  rw [e1] at hh
  rw [e2] at ha
  simp only [body, cnt_seq, cnt_pre, cnt_mid, cnt_post]
  constructor
  · have : (t 4).length * (14 * M + 24) = (t 4).length * (8 * M + 14) + (t 4).length * (6 * M + 10) := by
      ring
    omega
  · have : (t 4).length * (14 * M + 24) = (t 4).length * (8 * M + 14) + (t 4).length * (6 * M + 10) := by
      ring
    omega

theorem cnt_main_bounds (M : ℕ) (t : Tape.Store 16) :
    (t 8).length * (2 * M + 4 + (t 4).length * (14 * M + 24)) ≤ cnt M main t ∧
      cnt M main t ≤ 2 + (t 8).length *
        (2 * M + 4 + (12 * (2 * M + 3) + 4 + (t 4).length * (14 * M + 24))) := by
  refine cnt_loop_bounds M 8 body t fun j _ => ?_
  have h := cnt_body_bounds M (tailAt 8 ((roundStep 8 body)^[j] t))
  rwa [tailAt_iter_preserved (show body.CoinFree from rfl)
    (show body.Preserves 4 from preserves_of_preservesB rfl) (by decide)] at h

theorem noGrow_rest : (Prog.seq init (.seq main finA)).NoGrow := by decide
theorem noGrow_finB : finB.NoGrow := by decide

theorem steps_le (A B ss uu vv : List Bool) :
    exactTime prog (S16 A B ss uu vv [] [] [] [] [] [] [] [] [] [] []) ≤
      2 * (2 * (A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2) + 5) +
        20 * (A.length + bitsVal A + 1) *
          (A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2 + 1) +
        (4 * (2 * (A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2) + 3) +
          (2 + bitsVal A * (2 * (A.length + B.length + ss.length + uu.length + vv.length +
            bitsVal A + 2) + 4 + (12 * (2 * (A.length + B.length + ss.length + uu.length +
              vv.length + bitsVal A + 2) + 3) + 4 + vv.length * (14 * (A.length + B.length +
                ss.length + uu.length + vv.length + bitsVal A + 2) + 24)))) +
          5 * (2 * (A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2) + 3)) +
        16 * (2 * (A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2) + 3) := by
  set M := A.length + B.length + ss.length + uu.length + vv.length + bitsVal A + 2
  set s0 : Tape.Store 16 := S16 A B ss uu vv [] [] [] [] [] [] [] [] [] [] []
  set s1 : Tape.Store 16 :=
    S16 A B ss uu vv [] [] (List.replicate (bitsVal A) true) [] [] [] [] [] [] [] K
  set s0' : Tape.Store 16 := (Prim.cons 15 false).apply ((Prim.cons 15 true).apply s0)
  have h0 : maxLen s0 ≤ M := (maxLen_le_iff _ _).mpr fun i => by
    fin_cases i <;> simp [s0, M] <;> omega
  have h0a : maxLen ((Prim.cons 15 true).apply s0) ≤ M := (maxLen_le_iff _ _).mpr fun i => by
    fin_cases i <;> simp [s0, M, Prim.apply] <;> omega
  have h0' : maxLen s0' ≤ M := (maxLen_le_iff _ _).mpr fun i => by
    fin_cases i <;> simp [s0', s0, M, Prim.apply] <;> omega
  have h1 : maxLen s1 ≤ M := (maxLen_le_iff _ _).mpr fun i => by
    fin_cases i <;> simp [s1, M] <;> omega
  have hsetup : exactTime setup s0 ≤ 2 * (2 * M + 5) + 20 * (A.length + bitsVal A + 1) * (M + 1) := by
    have hm : MaxLe M setup s0 := ⟨h0, h0a, maxLe_unaryB (src := 0) (rem := 5) (cnt := 6)
      (dst := 7) (tmp := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s0' (by simp [s0', s0, Prim.apply])
      (by simp [s0', s0, Prim.apply]) (by simp [s0', s0, Prim.apply]) (by simp [s0', s0, Prim.apply])
      h0' (by simp [s0', s0, Prim.apply, M]; omega)⟩
    have hc := cnt_unaryB_le (src := 0) (rem := 5) (cnt := 6) (dst := 7) (tmp := 8) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s0' (by simp [s0', s0, Prim.apply])
      (by simp [s0', s0, Prim.apply]) (by simp [s0', s0, Prim.apply]) (by simp [s0', s0, Prim.apply]) M
    have e : (s0' 0).length + bitsVal (s0' 0) + 1 = A.length + bitsVal A + 1 := by
      simp [s0', s0, Prim.apply]
    rw [e] at hc
    have ec : cnt M setup s0 = 2 * (M + 1) + 3 + (2 * (M + 1) + 3 + cnt M (unaryB 0 5 6 7 8) s0') :=
      rfl
    have := exactTime_le_cnt setup s0 hm
    omega
  have hrest := exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_rest s1 h1)
  have hfin := exactTime_le_cnt _ _ (maxLe_of_noGrow finB noGrow_finB
    (run (.seq init (.seq main finA)) s1) ((maxLen_run_noGrow noGrow_rest s1).trans h1))
  rw [cnt_finB] at hfin
  have hm := (cnt_main_bounds M (Function.update (G A B ss uu vv 0) 8
    (List.replicate (bitsVal A) true))).2
  have e8 : (Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true) 8).length =
      bitsVal A := by simp
  have e4 : (Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true) 4).length =
      vv.length := by simp
  rw [e8, e4] at hm
  have hi : run init s1 = Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true) :=
    run_init A B ss uu vv
  simp only [cnt_seq, hi, cnt_init, cnt_finA] at hrest
  have e1 : run (Prog.seq setup (.seq init (.seq main finA))) s0 =
      run (Prog.seq init (.seq main finA)) s1 := by rw [run_seq, run_setup]
  have e0 : run setup s0 = s1 := run_setup A B ss uu vv
  rw [prog, exactTime_seq', partA, exactTime_seq', e0, e1]
  omega

theorem preserves_list {p : Prog 16}
    (h : ∀ c : Fin 16, c ∈ [0, 1, 2, 3, 4, 7, 15] → p.preservesB c = true) :
    ∀ c ∈ ([0, 1, 2, 3, 4, 7, 15] : List (Fin 16)), p.Preserves c :=
  fun c hc => preserves_of_preservesB (h c hc)

theorem steps_ge (A B ss uu vv : List Bool) :
    4 * (2 * max A.length (max B.length (max ss.length (max uu.length (max vv.length
        (max (bitsVal A) 2))))) + 3) +
      bitsVal A * (2 * max A.length (max B.length (max ss.length (max uu.length (max vv.length
        (max (bitsVal A) 2))))) + 4 + vv.length * (14 * max A.length (max B.length
          (max ss.length (max uu.length (max vv.length (max (bitsVal A) 2))))) + 24)) ≤
      exactTime prog (S16 A B ss uu vv [] [] [] [] [] [] [] [] [] [] []) := by
  rw [prog, exactTime_seq', partA, exactTime_seq', run_setup, exactTime_seq', run_init,
    exactTime_seq']
  set m0 := max A.length (max B.length (max ss.length (max uu.length (max vv.length
    (max (bitsVal A) 2)))))
  set s1 : Tape.Store 16 :=
    S16 A B ss uu vv [] [] (List.replicate (bitsVal A) true) [] [] [] [] [] [] [] K
  set s3 := Function.update (G A B ss uu vv 0) 8 (List.replicate (bitsVal A) true)
  have mi : MaxGe m0 init s1 := (maxGe_of_preserves_list (p := init) rfl s1 _
    (preserves_list (by decide))).mono (by simp [s1, m0])
  have mm : MaxGe m0 main s3 := (maxGe_of_preserves_list (p := main) rfl s3 _
    (preserves_list (by decide))).mono (by simp [s3, m0])
  have li := cnt_le_exactTime init s1 mi
  have lm := (cnt_main_bounds m0 s3).1.trans (cnt_le_exactTime main s3 mm)
  have e8 : (s3 8).length = bitsVal A := by simp [s3]
  have e4 : (s3 4).length = vv.length := by simp [s3]
  rw [e8, e4] at lm
  rw [cnt_init] at li
  omega

theorem arith_upper (F S M a n w T : ℕ) (hX : M + 1 ≤ 5 * S) (ha : a + n + 1 ≤ 2 * F)
    (hn : n ≤ F) (hnw : n * w ≤ F) (hF : 1 ≤ F)
    (hT : T ≤ 2 * (2 * M + 5) + 20 * (a + n + 1) * (M + 1) + (4 * (2 * M + 3) +
      (2 + n * (2 * M + 4 + (12 * (2 * M + 3) + 4 + w * (14 * M + 24)))) + 5 * (2 * M + 3)) +
      16 * (2 * M + 3)) :
    T ≤ 1000 * (F * S + 1) := by
  have p1 : 20 * (a + n + 1) * (M + 1) ≤ 20 * (2 * F) * (5 * S) := Nat.mul_le_mul (by omega) hX
  have p3 : n * (2 * M + 4 + (12 * (2 * M + 3) + 4 + w * (14 * M + 24))) =
      n * (26 * M + 44) + (n * w) * (14 * M + 24) := by ring
  have p4 : n * (26 * M + 44) ≤ F * (44 * (5 * S)) := Nat.mul_le_mul hn (by omega)
  have p5 : (n * w) * (14 * M + 24) ≤ F * (24 * (5 * S)) := Nat.mul_le_mul hnw (by omega)
  have p6 : 54 * M + 87 ≤ 87 * (5 * S) := by omega
  have p7 : S ≤ F * S := Nat.le_mul_of_pos_left S hF
  nlinarith

theorem arith_lower (F S m0 n w T : ℕ) (hFd : F = n * w + n + 1) (h2 : S ≤ 6 * m0)
    (hT : 4 * (2 * m0 + 3) + n * (2 * m0 + 4 + w * (14 * m0 + 24)) ≤ T) :
    F * S ≤ 6 * T := by
  have q1 : F * S ≤ F * (6 * m0) := Nat.mul_le_mul_left _ h2
  have q3 : n * (m0 + w * m0) ≤ n * (2 * m0 + 4 + w * (14 * m0 + 24)) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left w (show m0 ≤ 14 * m0 + 24 by omega); omega)
  subst hFd
  nlinarith

theorem canon_eq (n w : ℕ) :
    canon Decrypt 16 [n, w] =
      S16 (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size w) w)
        ((List.replicate n 0).flatMap (Component.bitsBE w)) ((List.replicate n 0).flatMap (Component.bitsBE w))
        ([0].flatMap (Component.bitsBE w)) [] [] [] [] [] [] [] [] [] [] [] := by
  rw [canon, show Decrypt.zeroInputs [n, w] = [List.replicate n 0, List.replicate n 0, [0]] by
    simp [Component.zeroInputs, Decrypt, pt, Component.env, Size.eval], inputStore_eq]

/-- The size of the problem: `n w + n + w + ⌈log₂ n⌉ + ⌈log₂ w⌉ + 1`. -/
def S (n w : ℕ) : ℕ := n * w + n + w + Nat.clog 2 n + Nat.clog 2 w + 1

/-- The number of terms, weighted: `n w + n + 1`. -/
def F (n w : ℕ) : ℕ := n * w + n + 1

theorem steps_bounds (n w : ℕ) :
    exactTime prog (canon Decrypt 16 [n, w]) ≤ 1000 * (F n w * S n w + 1) ∧
      F n w * S n w ≤ 6 * exactTime prog (canon Decrypt 16 [n, w]) := by
  rw [canon_eq]
  have hca := clog_le_size n
  have hcb := clog_le_size w
  have hsa := size_le_clog n
  have hsb := size_le_clog w
  have hsn := size_le_self n
  have hn := bitsVal_bitsBE_size n
  have hls : ((List.replicate n 0).flatMap (Component.bitsBE w)).length = n * w := by simp
  have hlv : ([0].flatMap (Component.bitsBE w)).length = w := by simp
  constructor
  · have hu := steps_le (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size w) w)
      ((List.replicate n 0).flatMap (Component.bitsBE w)) ((List.replicate n 0).flatMap (Component.bitsBE w))
      ([0].flatMap (Component.bitsBE w))
    simp only [Component.length_bitsBE, hls, hlv, hn] at hu
    exact arith_upper (F n w) (S n w) _ (Nat.size n) n w _ (by simp only [S]; omega)
      (by simp only [F]; omega) (by simp only [F]; omega) (by simp only [F]; omega)
      (by simp only [F]; omega) hu
  · have hl := steps_ge (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size w) w)
      ((List.replicate n 0).flatMap (Component.bitsBE w)) ((List.replicate n 0).flatMap (Component.bitsBE w))
      ([0].flatMap (Component.bitsBE w))
    simp only [Component.length_bitsBE, hls, hlv, hn] at hl
    exact arith_lower (F n w) (S n w) _ n w _ rfl (by simp only [S]; omega) hl

end DecryptTM

/-- **`Decrypt` on column primitives**, `Θ((n w + n + 1) S)` steps for
`S = n w + n + w + ⌈log₂ n⌉ + ⌈log₂ w⌉ + 1`. -/
def Decrypt.tm : Circuit.Impl Decrypt :=
  progImpl Decrypt Decrypt.shaped DecryptTM.prog
    (.mul (.add (.mul "n" "w") (.add "n" 1))
    (.add (.mul "n" "w") (.add "n" (.add "w" (.add (.clog2 "n") (.add (.clog2 "w") 1))))))
    DecryptTM.implements (by decide)
    ⟨1000, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have h := DecryptTM.steps_bounds n w
      have e1 : Decrypt.env [n, w] "n" = n := rfl
      have e2 : Decrypt.env [n, w] "w" = w := rfl
      have e : (Size.mul (.add (.mul "n" "w") (.add "n" 1)) (.add (.mul "n" "w") (.add "n"
          (.add "w" (.add (.clog2 "n") (.add (.clog2 "w") 1)))))).eval 0 (Decrypt.env [n, w]) =
          DecryptTM.F n w * DecryptTM.S n w := by
        simp only [Size.eval, e1, e2, DecryptTM.F, DecryptTM.S]
        ring
      rw [e]
      exact ⟨h.1, by omega⟩⟩

end SigabaNeo.Lattices.PKE.Regev
