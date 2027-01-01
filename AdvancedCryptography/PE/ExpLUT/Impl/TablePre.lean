import PE.ExpLUT.Impl.TableInit

/-!
# The prelude of the `TableParse` machine

The input store (`inputStore_eq`), the run of the prelude (`run_pre`) and the degenerate
parameters.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog
open AdvancedCryptography.PE.BranchingProgram

namespace TableTM

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : TableParse.Admissible ps xs) :
    ∃ S b T M Wl w l, ps = [S, b, T, M, Wl] ∧ xs = [w, [l]] ∧ w.length = M ∧
      (∀ y ∈ w, y < 2) ∧ l < 2 ^ Wl := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [S, b, T, M, Wl], [w, l], _, _ =>
    simp [TableParse, pt, Component.env, Size.eval, List.lookup] at hsh
    obtain ⟨⟨hw, hwb⟩, ⟨hl1, hlb⟩⟩ := hsh
    match l, hl1 with
    | [l], _ =>
      exact ⟨S, b, T, M, Wl, w, l, rfl, rfl, hw, fun y hy => Nat.lt_succ_of_le (hwb y hy),
        by simpa using hlb⟩

/-- The input store. -/
def I0 (S b T M Wl : ℕ) (W : List Bool) (l : ℕ) : List (List Bool) :=
  [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size b) b, Component.bitsBE (Nat.size T) T,
    Component.bitsBE (Nat.size M) M, Component.bitsBE (Nat.size Wl) Wl, W, Component.bitsBE Wl l]

theorem inputStore_eq (S b T M Wl l : ℕ) (w : List ℕ) :
    TableParse.inputStore 48 [S, b, T, M, Wl] [w, [l]] =
      ofList (I0 S b T M Wl (w.flatMap (Component.bitsBE 1)) l) := by
  funext i
  simp only [Component.inputStore, Component.words, I0, ofList_apply]
  congr 1
  simp [TableParse, pt, Component.env, Size.eval, List.lookup]


/-! ### Helpers -/

theorem lead_bitsBE : ∀ (n x : ℕ), x < 2 ^ n → lead false (Component.bitsBE n x) = n - Nat.size x
  | 0, x, h => by simp [Component.bitsBE]
  | n + 1, x, h => by
    rw [bitsBE_succ]
    by_cases hx : x < 2 ^ n
    · rw [Nat.testBit_eq_false_of_lt hx, lead, if_pos rfl, lead_bitsBE n x hx]
      have := Nat.size_le.mpr hx
      omega
    · have h1 : Nat.size x = n + 1 :=
        le_antisymm (Nat.size_le.mpr h) (Nat.lt_size.mpr (by omega))
      have h2 : x.testBit n = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x / 2 ^ n = 1 := by
          have h3 : 2 ^ n ≤ x := by omega
          have h4 : x < 2 * 2 ^ n := by rw [pow_succ] at h; omega
          have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr h4
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega : 1 * 2 ^ n ≤ x)
          omega
        simp [this]
      rw [h2, lead, if_neg (by simp), h1]; simp

theorem bitsVal_replicate_false_append (k : ℕ) (l : List Bool) :
    bitsVal (List.replicate k false ++ l) = bitsVal l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

theorem replicate_append_bitsBE {n x : ℕ} (k : ℕ) (hx : x < 2 ^ n) :
    List.replicate k false ++ Component.bitsBE n x = Component.bitsBE (k + n) x := by
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_replicate_false_append, bitsVal_bitsBE, Nat.mod_eq_of_lt hx]

theorem succ_iterate_zero : ∀ n : ℕ, Nat.succ^[n] 0 = n
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', succ_iterate_zero n]

section
variable {k : ℕ}

/-- A counted loop whose body appends `m` copies of `x` to tape `d`. -/
theorem run_forN_rep (c t d : Fin k) (body : Prog k) (x : Bool) (m : ℕ) (s : Tape.Store k)
    (hc : s c = []) (hcd : c ≠ d)
    (hbody : ∀ v w, run body (Function.update (Function.update s d v) c w) =
      Function.update (Function.update s d (v ++ List.replicate m x)) c w) :
    run (forN c t body) s = Function.update s d (s d ++ List.replicate ((s t).length * m) x) := by
  rw [run_forN c t body (fun n => Function.update s d (s d ++ List.replicate (n * m) x))
    Nat.succ (fun a w => by
      rw [hbody, List.append_assoc, ← List.replicate_add, Nat.succ_mul]) 0 s
    (by simp)]
  rw [succ_iterate_zero]
  funext i
  by_cases hi : i = c
  · subst hi; simp [Function.update_of_ne hcd, hc]
  · simp [hi]

theorem run_snoc_rep (c d : Fin k) (x : Bool) (s : Tape.Store k) (hcd : c ≠ d) (v w : List Bool) :
    run (prim (.snoc d x)) (Function.update (Function.update s d v) c w) =
      Function.update (Function.update s d (v ++ List.replicate 1 x)) c w := by
  rw [run_prim]
  simp only [Prim.apply, Function.update_of_ne hcd.symm, Function.update_self, List.replicate_one]
  rw [Function.update_comm hcd.symm, Function.update_idem, Function.update_comm hcd]

/-- Doubling `|t|` times. -/
theorem run_forN_dbl (c t d e : Fin k) (s : Tape.Store k) (hcd : c ≠ d) (hed : e ≠ d) (hce : c ≠ e)
    (hc : s c = []) (he : s e = []) (n : ℕ) (hd : s d = List.replicate n true) :
    run (forN c t (dbl d e)) s = Function.update s d (List.replicate (2 ^ (s t).length * n) true) := by
  rw [run_forN c t (dbl d e) (fun j => Function.update s d (List.replicate (2 ^ j * n) true))
    Nat.succ (fun a w => by
      rw [run_dbl d e hed _ (by simp [hce.symm, Function.update_of_ne hed, he]) (2 ^ a * n)
        (by simp [hcd.symm])]
      rw [pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      rw [Function.update_comm hcd, Function.update_idem, Function.update_comm hcd.symm]) 0 s
    (by rw [pow_zero, Nat.one_mul, ← hd, Function.update_eq_self])]
  rw [succ_iterate_zero]
  funext i
  by_cases hi : i = c
  · subst hi; simp [Function.update_of_ne hcd, hc]
  · simp [hi]

end

/-! ### The prelude blocks -/

theorem subOne_eq {S : ℕ} (hS : 0 < S) :
    (carryOp subBit (Component.bitsBE (Nat.size S) S)
      (List.replicate (Component.bitsBE (Nat.size S) S).length false ++ [true]).tail).2 =
      Component.bitsBE (Nat.size S) (S - 1) := by
  have hn : 0 < Nat.size S := Nat.size_pos.mpr hS
  have hl : (Component.bitsBE (Nat.size S) S).length =
      ((List.replicate (Component.bitsBE (Nat.size S) S).length false ++ [true]).tail).length := by simp
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  have h := bitsVal_sub _ _ hl
  rw [bitsVal_oneW, bitsVal_bitsBE_size, Component.length_bitsBE,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h
  have hlt : S < 2 ^ Nat.size S := Nat.lt_size_self S
  have : ((S : ℤ) - 1) % 2 ^ Nat.size S = ((S - 1 : ℕ) : ℤ) := by
    rw [Int.emod_eq_of_lt (by omega) (by
      have : (S : ℤ) < 2 ^ Nat.size S := by exact_mod_cast hlt
      omega)]
    omega
  rw [Nat.cast_one, this] at h
  simp only [Component.length_bitsBE]
  exact_mod_cast h

theorem drop_lead_bitsBE {n x : ℕ} (hx : x < 2 ^ n) :
    (Component.bitsBE n x).drop (min n (lead false (Component.bitsBE n x))) = Component.bitsBE (Nat.size x) x := by
  have hs := Nat.size_le.mpr hx
  rw [lead_bitsBE _ _ hx, min_eq_right (by omega)]
  conv_lhs => rw [show n = (n - Nat.size x) + Nat.size x by omega,
    ← replicate_append_bitsBE _ (Nat.lt_size_self x)]
  rw [List.drop_left' (by simp)]

theorem run_preA {S : ℕ} (hS : 0 < S) (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S) :
    run preA s = Function.update (Function.update (Function.update (Function.update s 19 [])
      20 []) 8 (List.replicate (aw S) true)) 18 [] := by
  simp only [preA, seqs, run_seq, cp, clr, run_prim, Prim.apply,
    Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_idem, h0, carryOp_oneOp_snd]
  rw [run_skipZ _ _ _ (by decide)]
  simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_idem, h0, subOne_eq hS, carryOp_oneAllOp_snd]
  have hlt : S - 1 < 2 ^ Nat.size S := by have := Nat.lt_size_self S; omega
  rw [Component.length_bitsBE, drop_lead_bitsBE hlt, Component.length_bitsBE,
    show aw S = Nat.size (S - 1) + 8 from TableSpec.tableAddress_eq S hS]
  simp only [List.replicate_add, List.append_assoc]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | simp_all

/-- Simplification of the updates of a store at literal tapes. -/
macro "usimp" : tactic => `(tactic| simp only [Function.update_self, ne_eq, Fin.reduceEq,
  not_false_eq_true, Function.update_of_ne, Function.update_idem])

/-- Equality of update chains. -/
macro "ufin" : tactic => `(tactic| (funext i <;> simp only [Function.update_apply] <;>
  split_ifs <;> (first | rfl | simp_all)))

theorem iterate_cons (x : Bool) (l : List Bool) : ∀ n : ℕ,
    (List.cons x)^[n] l = List.replicate n x ++ l
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_cons x l n, List.replicate_succ, List.cons_append]

theorem size_le_aw {S : ℕ} (hS : 0 < S) : Nat.size S ≤ aw S := by
  rw [show aw S = Nat.size (S - 1) + 8 from TableSpec.tableAddress_eq S hS]
  have h1 := Nat.lt_size_self (S - 1)
  have : S < 2 ^ (Nat.size (S - 1) + 8) := by
    rw [pow_add]; have := Nat.two_pow_pos (Nat.size (S - 1)); omega
  exact Nat.size_le.mpr this

theorem run_preB (A : ℕ) (s : Tape.Store 48) (h8 : s 8 = List.replicate A true) :
    run preB s = Function.update (Function.update (Function.update s 7
      (List.replicate (A + 1) true)) 9 (List.replicate (A + 1) false)) 10
      (List.replicate A false ++ [true]) := by
  simp only [preB, seqs, run_seq, cp, run_prim, Prim.apply]
  usimp
  simp only [h8, carryOp_zeroOp_snd, carryOp_oneOp_snd, ← List.replicate_succ',
    List.length_replicate, List.replicate_succ, List.cons_append, List.tail_cons, List.length_cons]

theorem run_preS {S : ℕ} (hS : 0 < S) (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S)
    (h7 : s 7 = List.replicate (aw S + 1) true) :
    run preS s = Function.update (Function.update (Function.update s 11
      (Component.bitsBE (aw S + 1) S)) 20 []) 21 [] := by
  simp only [preS, seqs, run_seq, cp, run_prim, Prim.apply]
  rw [run_dropBy _ _ _ (by decide)]
  usimp
  rw [run_loop_one 20 11 _ (List.cons false) (by decide) (fun s => by rw [run_prim]; rfl)]
  usimp
  rw [iterate_cons, h0, h7, List.length_drop, List.length_replicate, Component.length_bitsBE,
    replicate_append_bitsBE _ (Nat.lt_size_self S),
    show aw S + 1 - Nat.size S + Nat.size S = aw S + 1 by have := size_le_aw hS; omega]
  ufin

theorem run_preC {S : ℕ} (s : Tape.Store 48) (h0 : s 0 = Component.bitsBE (Nat.size S) S)
    (h19 : s 19 = []) (h20 : s 20 = []) (h12 : s 12 = []) (h21 : s 21 = []) :
    run preC s = Function.update (Function.update s 12 (List.replicate (256 * S) true)) 18 [] := by
  simp only [preC, seqs, run_seq, cp, clr, run_prim, Prim.apply]
  usimp
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by usimp; exact h19) (by usimp; exact h20)
    (by usimp; exact h12) (by usimp; exact h21)]
  usimp
  simp only [h0, bitsVal_append_one, bitsVal_bitsBE_size, Bool.toNat_false, Nat.add_zero]
  rw [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * S))))))) = 256 * S by ring]
  ufin

theorem run_preP {A C : ℕ} (s : Tape.Store 48) (h8 : s 8 = List.replicate A true)
    (h12 : s 12 = List.replicate C true) (h13 : s 13 = []) (h20 : s 20 = []) (h21 : s 21 = []) :
    run preP s = Function.update s 13 (List.replicate (2 ^ A - C) true) := by
  simp only [preP, seqs, run_seq, run_prim, Prim.apply]
  rw [run_forN_dbl 20 8 13 21 _ (by decide) (by decide) (by decide) (by usimp; exact h20)
    (by usimp; exact h21) 1 (by usimp; rw [h13]; rfl)]
  rw [run_dropBy _ _ _ (by decide)]
  usimp
  rw [h8, h12, List.length_replicate, List.length_replicate, Nat.mul_one, List.drop_replicate]
  ufin

theorem run_preU {b : ℕ} (s : Tape.Store 48) (h1 : s 1 = Component.bitsBE (Nat.size b) b)
    (h19 : s 19 = []) (h20 : s 20 = []) (h17 : s 17 = []) (h21 : s 21 = []) (h14 : s 14 = []) :
    run preU s = Function.update (Function.update s 17 (List.replicate b true)) 14
      (List.replicate (2 ^ b) true) := by
  simp only [preU, seqs, run_seq, run_prim, Prim.apply]
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ h19 h20 h17 h21]
  rw [run_forN_dbl 20 17 14 21 _ (by decide) (by decide) (by decide) (by usimp; exact h20)
    (by usimp; exact h21) 1 (by usimp; rw [h14]; rfl)]
  usimp
  rw [h1, bitsVal_bitsBE_size, List.length_replicate, Nat.mul_one]

theorem run_preZ {b : ℕ} (s : Tape.Store 48) (h17 : s 17 = List.replicate b true) :
    run preZ s = Function.update s 16 (List.replicate b false) := by
  simp only [preZ, seqs, run_seq, cp, run_prim, Prim.apply]
  usimp
  rw [h17, carryOp_zeroOp_snd, List.length_replicate]

theorem run_preT {T : ℕ} (s : Tape.Store 48) (h2 : s 2 = Component.bitsBE (Nat.size T) T)
    (h19 : s 19 = []) (h20 : s 20 = []) (h15 : s 15 = []) (h21 : s 21 = []) :
    run preT s = Function.update s 15 (List.replicate T true) := by
  rw [preT, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ h19 h20 h15 h21, h2, bitsVal_bitsBE_size]

theorem run_preTab {T W b : ℕ} (s : Tape.Store 48) (h15 : s 15 = List.replicate T true)
    (h14 : s 14 = List.replicate W true) (h17 : s 17 = List.replicate b true)
    (h42 : s 42 = []) (h43 : s 43 = []) (h44 : s 44 = []) (h33 : s 33 = []) :
    run preTab s = Function.update s 33 (List.replicate (T * W * b) false) := by
  rw [preTab, run_forN_rep 42 15 33 _ false (W * b) s h42 (by decide) (fun v w => by
    rw [run_forN_rep 43 14 33 _ false b _ (by usimp; exact h43) (by decide) (fun v' w' => by
      rw [run_forN_rep 44 17 33 _ false 1 _ (by usimp; exact h44) (by decide)
        (fun v'' w'' => run_snoc_rep 44 33 false _ (by decide) v'' w'')]
      usimp
      rw [h17, List.length_replicate, Nat.mul_one]
      ufin)]
    usimp
    rw [h14, List.length_replicate]
    ufin)]
  rw [h15, h33, List.length_replicate, List.nil_append, Nat.mul_assoc]

theorem run_preR {C A1 : ℕ} (s : Tape.Store 48) (h12 : s 12 = List.replicate C true)
    (h7 : s 7 = List.replicate A1 true) (h43 : s 43 = []) (h44 : s 44 = []) (h34 : s 34 = []) :
    run preR s = Function.update s 34 (List.replicate (C * A1) false) := by
  rw [preR, run_forN_rep 43 12 34 _ false A1 s h43 (by decide) (fun v w => by
    rw [run_forN_rep 44 7 34 _ false 1 _ (by usimp; exact h44) (by decide)
      (fun v'' w'' => run_snoc_rep 44 34 false _ (by decide) v'' w'')]
    usimp
    rw [h7, List.length_replicate, Nat.mul_one]
    ufin)]
  rw [h12, h34, List.length_replicate, List.nil_append]

theorem run_preD {Wl : ℕ} (s : Tape.Store 48) (h6 : (s 6).length = Wl) (h26 : s 26 = [])
    (h27 : s 27 = []) (h28 : s 28 = []) (h29 : s 29 = []) :
    run preD s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s 22 (s 5)) 23 (s 6))
      24 (List.replicate Wl false)) 25 (List.replicate Wl false ++ [true]).tail) 26 [false]) 27
      [false]) 28 [false]) 29 [false] := by
  simp only [preD, seqs, run_seq, cp, run_prim, Prim.apply]
  usimp
  rw [h26, h27, h28, h29, carryOp_zeroOp_snd, carryOp_oneOp_snd, List.length_replicate, h6]

set_option maxHeartbeats 4000000 in
/-- **The prelude.** -/
theorem run_pre {S : ℕ} (hS : 0 < S) (b T M Wl : ℕ) (W : List Bool) (l : ℕ) :
    run pre (ofList (I0 S b T M Wl W l)) = G (c0 S b T M Wl W l) (m0 S b T Wl W l) := by
  simp only [pre, seqs, run_seq]
  rw [run_preA hS _ rfl]
  rw [run_preB (aw S) _ (by usimp <;> rfl)]
  rw [run_preS hS _ (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preC _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preP _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preU _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preZ _ (by usimp <;> rfl)]
  rw [run_preT _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  rw [run_tail]
  rw [run_preR _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  rw [run_preD (Wl := Wl) _ (by usimp; simp [I0, Component.length_bitsBE]) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl) (by usimp <;> rfl)]
  funext i
  fin_cases i <;> simp [G, Gl, c0, m0, I0, Function.update_apply]

/-! ### The outputs and the degenerate parameters -/

set_option maxHeartbeats 4000000 in
/-- The output moves. -/
theorem run_outp (s : Tape.Store 48) : run outp s = ofList [s 32, s 33, s 47] := by
  funext i
  fin_cases i <;> simp [outp, seqs, cp, clr, run_prim, Prim.apply, Function.update_apply]

theorem outputStore0_eq (S b T M Wl : ℕ) (o tab mode : List ℕ) :
    TableParse.outputStore0 48 [S, b, T, M, Wl] [o, tab, mode] =
      ofList [o.flatMap (Component.bitsBE 1), tab.flatMap (Component.bitsBE b), mode.flatMap (Component.bitsBE 1)] := by
  funext i
  simp only [Component.outputStore0, Component.words, ofList_apply]
  congr 1

theorem bitsBE_zero_rep (w : ℕ) : Component.bitsBE w 0 = List.replicate w false := by
  rw [Component.bitsBE, show (Nat.testBit 0) = fun _ => false from funext Nat.zero_testBit]
  simp

theorem flatMap_zeros_bitsBE (n w : ℕ) :
    (zeros n).flatMap (Component.bitsBE w) = List.replicate (n * w) false := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    simp only [zeros, List.replicate_succ, List.flatMap_cons] at ih ⊢
    rw [ih, bitsBE_zero_rep, Nat.succ_mul, Nat.add_comm, List.replicate_add]

/-- A counted loop whose body does nothing but its counter. -/
theorem run_forN_id {k : ℕ} (c t : Fin k) (body : Prog k) (s : Tape.Store k) (hc : s c = [])
    (hb : ∀ w, run body (Function.update s c w) = Function.update s c w) :
    run (forN c t body) s = s := by
  rw [run_forN c t body (fun _ : Unit => s) id (fun _ w => hb w) () s rfl]
  rw [← hc, Function.update_eq_self]

theorem bitsBE_size_zero' : Component.bitsBE (Nat.size 0) 0 = [] := by simp [Component.bitsBE]

theorem bitsBE_size_ne_nil {T : ℕ} (hT : 0 < T) : Component.bitsBE (Nat.size T) T ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [Component.length_bitsBE] at this
  exact (Nat.size_pos.mpr hT).ne' this

theorem run_degS0 (b T : ℕ) (s : Tape.Store 48) (h1 : s 1 = Component.bitsBE (Nat.size b) b)
    (h2 : s 2 = Component.bitsBE (Nat.size T) T) (hz : ∀ i : Fin 48, 7 ≤ i.val → s i = []) :
    run degS0 s 32 = [false] ∧ run degS0 s 33 = List.replicate (T * 2 ^ b * b) false ∧
      run degS0 s 47 = List.replicate T false := by
  have z : ∀ i : ℕ, (h : i < 48) → 7 ≤ i → s ⟨i, h⟩ = [] := fun i h hi => hz ⟨i, h⟩ hi
  simp only [degS0, seqs, run_seq]
  rw [run_preU _ h1 (z 19 (by omega) (by omega)) (z 20 (by omega) (by omega))
    (z 17 (by omega) (by omega)) (z 21 (by omega) (by omega)) (z 14 (by omega) (by omega))]
  rw [run_preT _ (by usimp; exact h2) (by usimp; exact z 19 (by omega) (by omega))
    (by usimp; exact z 20 (by omega) (by omega)) (by usimp; exact z 15 (by omega) (by omega))
    (by usimp; exact z 21 (by omega) (by omega))]
  rw [run_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp; exact z 42 (by omega) (by omega))
    (by usimp; exact z 43 (by omega) (by omega)) (by usimp; exact z 44 (by omega) (by omega))
    (by usimp; exact z 33 (by omega) (by omega))]
  simp only [cp, clr, run_prim, Prim.apply]
  usimp
  rw [run_forN_id 42 15 _ _ (by usimp; exact z 42 (by omega) (by omega)) (fun w => by
    rw [run_forN_id 43 14 _ _ (by usimp; exact z 43 (by omega) (by omega)) (fun w' => by
      rw [run_forN_id 44 20 _ _ (by usimp; exact z 44 (by omega) (by omega)) (fun w'' => by
        simp only [nop, run_prim, Prim.apply, Function.update_eq_self])])])]
  simp only [Prim.apply, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, carryOp_zeroOp_snd, List.length_replicate, hz 32 (by decide),
    and_self]

set_option maxHeartbeats 4000000 in
theorem run_prog_eq_T0 (S b M Wl l : ℕ) (w : List ℕ) :
    run prog (TableParse.inputStore 48 [S, b, 0, M, Wl] [w, [l]]) =
      TableParse.outputStore0 48 [S, b, 0, M, Wl] (TableParse.meaning [S, b, 0, M, Wl] [w, [l]] []) := by
  rw [inputStore_eq]
  have hm : TableParse.meaning [S, b, 0, M, Wl] [w, [l]] [] = [[0], zeros (0 * 2 ^ b), zeros 0] := by
    simp only [TableParse, par, List.getD_cons_succ, List.getD_cons_zero, tableParse]
    split_ifs <;> rfl
  rw [hm, outputStore0_eq, prog, run_seq, run_outp, body, run_ifBlank, if_pos (by simp [I0]; rfl)]
  simp only [degT0, run_prim, Prim.apply, Function.update_self, ne_eq, Fin.reduceEq,
    not_false_eq_true, Function.update_of_ne]
  simp [I0, zeros]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_prog_eq_S0 (b T M Wl l : ℕ) (hT : 0 < T) (w : List ℕ) :
    run prog (TableParse.inputStore 48 [0, b, T, M, Wl] [w, [l]]) =
      TableParse.outputStore0 48 [0, b, T, M, Wl] (TableParse.meaning [0, b, T, M, Wl] [w, [l]] []) := by
  rw [inputStore_eq]
  have hm : TableParse.meaning [0, b, T, M, Wl] [w, [l]] [] = [[0], zeros (T * 2 ^ b), zeros T] := by
    simp only [TableParse, par, List.getD_cons_succ, List.getD_cons_zero, tableParse]
    rfl
  rw [hm, outputStore0_eq, prog, run_seq, run_outp, body, run_ifBlank,
    if_neg (by simpa [I0] using bitsBE_size_ne_nil hT), run_ifBlank, if_pos (by simp [I0]; rfl)]
  obtain ⟨e1, e2, e3⟩ := run_degS0 b T (ofList (I0 0 b T M Wl (w.flatMap (Component.bitsBE 1)) l)) rfl rfl
    (fun i hi => by
      simp only [ofList_apply, I0]
      rw [List.getD_eq_default _ _ (by simp; omega)])
  rw [e1, e2, e3, flatMap_zeros_bitsBE, flatMap_zeros_bitsBE, Nat.mul_one]
  rfl

/-! ### The main case -/

theorem run_body_main {S T : ℕ} (hS : 0 < S) (hT : 0 < T) (b M Wl : ℕ) (W : List Bool) (l : ℕ) :
    run body (ofList (I0 S b T M Wl W l)) =
      run mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) := by
  rw [body, run_ifBlank, if_neg (by simpa [I0] using bitsBE_size_ne_nil hT), run_ifBlank,
    if_neg (by simpa [I0] using bitsBE_size_ne_nil hS), main_eq, run_seq, run_pre hS]

theorem exactTime_body_main {S T : ℕ} (hS : 0 < S) (hT : 0 < T) (b M Wl : ℕ) (W : List Bool)
    (l : ℕ) :
    exactTime body (ofList (I0 S b T M Wl W l)) =
      2 + exactTime pre (ofList (I0 S b T M Wl W l)) +
        exactTime mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) := by
  rw [body, exactTime_ifBlank, if_neg (by simpa [I0] using bitsBE_size_ne_nil hT),
    exactTime_ifBlank, if_neg (by simpa [I0] using bitsBE_size_ne_nil hS), main_eq,
    exactTime_seq, run_pre hS]
  omega

end TableTM

end AdvancedCryptography.ExpLUT.Arch
