import PE.ExpLUT.Impl.TablePre
import PE.ExpLUT.Impl.TableOut

/-!
# Correctness of the `TableParse` machine

`run_prog_eq`: on admissible inputs the program leaves the outputs of `TableParse.meaning` on the
first tapes and blanks elsewhere.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog
open TableSpec

namespace TableTM

theorem modes_bits (t : ℕ) :
    ((List.range (t + 1)).map (fun i => if i = t then 1 else 0)).flatMap (Component.bitsBE 1) =
      List.replicate t false ++ [true] := by
  rw [List.range_succ, List.map_append, List.flatMap_append]
  have e : (List.range t).map (fun i => if i = t then 1 else 0) = List.replicate t 0 := by
    rw [List.eq_replicate_iff]
    simp only [List.length_map, List.length_range, List.mem_map, List.mem_range, true_and]
    rintro _ ⟨i, hi, rfl⟩
    simp [Nat.ne_of_lt hi]
  rw [e]
  have e2 : ∀ n, (List.replicate n 0).flatMap (Component.bitsBE 1) = List.replicate n false := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  rw [e2]; simp; rfl

theorem run_prog_eq_main {S b T M Wl l : ℕ} {w : List ℕ} (hS : 0 < S) (hT : 0 < T)
    (hw : w.length = M) (hwb : ∀ y ∈ w, y < 2) (hl : l < 2 ^ Wl) :
    run prog (TableParse.inputStore 48 [S, b, T, M, Wl] [w, [l]]) =
      TableParse.outputStore0 48 [S, b, T, M, Wl] (TableParse.meaning [S, b, T, M, Wl] [w, [l]] []) := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  rw [inputStore_eq, Ops.flatMap_bitsBE_one hwb, prog, run_seq, run_body_main hS hT,
    run_mainRest _ _ _ _ _ _ _ hS hl, run_outp]
  have hm : TableParse.meaning [S, b, t + 1, M, Wl] [w, [l]] [] =
      tableParse S b (t + 1) ((natsToBits w).take l) := by
    simp only [TableParse, par, port, elem, List.getD_cons_succ, List.getD_cons_zero,
      List.headD_cons, Ops.fit_of_length hw]
  rw [hm, tableParse_eq S b t hS, outputStore0_eq]
  simp only [G_apply, Gl, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [g2_mEnd _ _ _ _ _ _ _ hS hl (by omega), tab_mEnd _ _ _ _ _ _ _ (by omega), mode_mEnd,
    modes_bits]
  simp only [Nat.add_sub_cancel, List.flatMap_assoc, List.flatMap_map]
  congr 2
  cases okB S t ((natsToBits w).take l) <;> rfl

/-- **Correctness**: the program writes the outputs of `TableParse` on the first tapes. -/
theorem run_prog_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : TableParse.Admissible ps xs) :
    run prog (TableParse.inputStore 48 ps xs) =
      TableParse.outputStore0 48 ps (TableParse.meaning ps xs []) := by
  obtain ⟨S, b, T, M, Wl, w, l, rfl, rfl, hw, hwb, hl⟩ := admissible hx
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; exact run_prog_eq_T0 S b M Wl l w
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS; exact run_prog_eq_S0 b T M Wl l hT w
  exact run_prog_eq_main hS hT hw hwb hl

end TableTM

end AdvancedCryptography.ExpLUT.Arch
