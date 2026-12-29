import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `MulMod` on column primitives

`MulMod.columns`: `a b mod q` in `Θ(w²)` steps, on seven tapes (`0` the parameter `w`, then the
output; `1` `a`; `2` `b`; `3` `q`; `4` the result; `5` scratch; `6` the counter): pad `a` and `q`
to `w + 2` bits, the Horner block `mulModB` (`w` rounds over the bits of `b`, each a fixed sequence
of primitives on words of at most `w + 3` bits), then clear and unpad.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- Clear the parameter and pad `a` and `q`. -/
def mulModPre : Prog 7 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 3 false),
    prim (.cons 3 false)]

/-- Clear `a` and `q`, drop the padding of the result and move it to tape `0`. -/
def mulModPost : Prog 7 :=
  seqs (prim (.clear 1)) [prim (.clear 3), prim (.tail 4), prim (.tail 4), prim (.copy 0 4),
    prim (.clear 4)]

/-- `MulMod` on seven tapes. -/
def mulModP : Prog 7 := seq mulModPre (seq (mulModB 4 1 2 3 5 6) mulModPost)

theorem wf_mulModP : mulModP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_mulModB (by decide) (by decide) (by decide),
    wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_mulModP : mulModP.CoinFree := rfl

theorem obl_mulModP : mulModP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_mulModB _ _ _ _ _ _) (obl_seqs (.prim _) (by prims_tac)))

theorem run_mulModPre (W A B Q : List Bool) :
    run mulModPre (ofList [W, A, B, Q]) =
      ofList [[], false :: false :: A, B, false :: false :: Q] := by
  funext i
  fin_cases i <;> simp [mulModPre, run_prim, Prim.apply]

theorem run_mulModPost (s : Store 7) (R : List Bool) (h5 : s 5 = [])
    (h6 : s 6 = []) :
    run mulModPost (Function.update (Function.update s 4 R) 2 []) = ofList [R.tail.tail] := by
  funext i
  fin_cases i <;> simp [mulModPost, run_prim, Prim.apply, h5, h6]

/-- **Correctness of the program.** -/
theorem run_mulModP (W : List Bool) {w a b q : ℕ} (ha : a < q) (hb : b < 2 ^ w)
    (hq : q < 2 ^ w) :
    run mulModP (ofList [W, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w q]) =
      ofList [Component.bitsBE w (a * b % q)] := by
  rw [mulModP, run_seq, run_mulModPre, run_seq]
  obtain ⟨R, hRl, hRv, hrun⟩ := run_mulModB (r := 4) (a := 1) (b := 2) (q := 3) (c := 5) (n := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ofList [[], false :: false :: Component.bitsBE w a, Component.bitsBE w b,
      false :: false :: Component.bitsBE w q] : Store 7) (m := w + 1)
    (by simp) (by simp) (by simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hq, pow_succ]; omega)
    (by simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (ha.trans hq), ha])
    (by simp) (by simp)
  rw [hrun, run_mulModPost _ _ rfl rfl]
  simp only [ofList_apply, show ((3 : Fin 7) : ℕ) = 3 from rfl, show ((2 : Fin 7) : ℕ) = 2 from rfl,
    show ((1 : Fin 7) : ℕ) = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero,
    bitsVal_pad_bitsBE (ha.trans hq), bitsVal_pad_bitsBE hq, bitsVal_bitsBE,
    Nat.mod_eq_of_lt hb] at hRv
  have hr : bitsVal R < 2 ^ w := by rw [hRv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hRl hr, hRv]

/-! ### The implementation -/

theorem canonStore_mulMod (w : ℕ) :
    canonStore MulMod 7 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0] := by
  rw [canonStore, show MulMod.zeroInputs [w] = [[0], [0], [0]] by
    simp [Component.zeroInputs, MulMod, residueComponent, port, Size.eval]]
  exact inputStore_residue3 7 w 0 0 0

theorem maxLen_canonStore_mulMod (w : ℕ) : maxLen (canonStore MulMod 7 [w]) ≤ w := by
  rw [canonStore_mulMod]
  exact maxLen_ofList_le (by simp [size_le_self])

theorem exactTime_mulModP_bounds (w : ℕ) :
    w * (2 * w + 8) ≤ exactTime mulModP (canonStore MulMod 7 [w]) ∧
      exactTime mulModP (canonStore MulMod 7 [w]) ≤ 200 * (w + 5) ^ 2 := by
  constructor
  · rw [canonStore_mulMod, mulModP, exactTime_seq, exactTime_seq, run_mulModPre]
    have h := le_exactTime_mulModB (r := 4) (a := 1) (b := 2) (q := 3) (c := 5) (n := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList [[], false :: false :: Component.bitsBE w 0, Component.bitsBE w 0,
        false :: false :: Component.bitsBE w 0] : Store 7)
    simp only [ofList_apply, show ((2 : Fin 7) : ℕ) = 2 from rfl,
      show ((1 : Fin 7) : ℕ) = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      Component.length_bitsBE, List.length_cons] at h
    have : w * (2 * w + 8) = w * (2 * (w + 1 + 1) + 4) := by ring
    omega
  · refine (exactTime_le_timeBound mulModP coinFree_mulModP w _
      (maxLen_canonStore_mulMod w)).trans ?_
    have hM := timeBound_mulModB_le (k := 7) 4 1 2 3 5 6 (lenBound mulModPre w)
    simp only [mulModP, mulModPre, mulModPost, seqs, timeBound, lenBound, Prim.pad,
      Prim.grow, lenBound_mulModB, add_zero] at hM ⊢
    nlinarith

/-- The machine of `MulMod.columns`. -/
noncomputable abbrev MulMod.columnsMachine : ComponentMachine := componentMachine (relay MulMod mulModP)

theorem MulMod.columns_implements :
    MulMod.columnsMachine.Implements MulMod fun ps => exactTime (relay MulMod mulModP) (canonStore MulMod 7 ps) :=
  implements_componentMachine MulMod mulModP wf_mulModP coinFree_mulModP obl_mulModP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, a, b, q, rfl, rfl, -, hb, hq, -, ha, -⟩ := admissible_residue3 h
      rw [show MulMod.meaning [w] [[a], [b], [q]] [] = [[a * b % q]] by
        simp [MulMod, residueComponent, arg, List.range_succ]]
      unfold MulMod
      rw [inputStore_residue3, run_mulModP _ ha hb hq, outputStore_residue1]

theorem MulMod.shaped : MulMod.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, q, rfl, rfl, -, -, hq, hpos, -, -⟩ := admissible_residue3 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [MulMod, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`MulMod` on column primitives**, in `Θ(w²)` steps. -/
def MulMod.columns : Impl MulMod :=
  columnsImpl MulMod MulMod.shaped mulModP ("w" * "w") MulMod.columns_implements rfl
    ⟨5000, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ := eq_singleton_of_length hps
    have h := exactTime_mulModP_bounds w
    have he : ((("w" : Size) * "w").eval 0 (MulMod.env [w])) = w * w := eval_ww w
    rw [he]
    have hw := Nat.le_mul_self w
    constructor
    · nlinarith [h.2]
    · nlinarith [h.1]⟩

end SigabaNeo.Circuit.Word
