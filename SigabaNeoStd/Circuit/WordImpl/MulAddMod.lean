import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `MulAddMod` on column primitives

`MulAddMod.columns`: `(c + a b) mod q` in `Θ(w²)` steps, on eight tapes (`0` the parameter `w`,
then the output; `1` `c`; `2` `a`; `3` `b`; `4` `q`; `5` the product; `6` scratch; `7` the
counter): pad `c`, `a`, `q` to `w + 2` bits, the Horner block `mulModB` (`a b mod q` on tape `5`),
the block `addModB` (`c := c + a b mod q`), then clear and unpad.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- Clear the parameter and pad `c`, `a`, `q`. -/
def mulAddModPre : Prog 8 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 2 false),
    prim (.cons 2 false), prim (.cons 4 false), prim (.cons 4 false)]

/-- Clear `a`, `q` and the product, drop the padding of the result and move it to tape `0`. -/
def mulAddModPost : Prog 8 :=
  seqs (prim (.clear 2)) [prim (.clear 4), prim (.clear 5), prim (.tail 1), prim (.tail 1),
    prim (.copy 0 1), prim (.clear 1)]

/-- `MulAddMod` on eight tapes. -/
def mulAddModP : Prog 8 :=
  seq mulAddModPre (seq (mulModB 5 2 3 4 6 7) (seq (addModB 1 5 4 6) mulAddModPost))

theorem wf_mulAddModP : mulAddModP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_mulModB (by decide) (by decide) (by decide),
    wf_addModB _ _ _ _, wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_mulAddModP : mulAddModP.CoinFree := rfl

theorem obl_mulAddModP : mulAddModP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_mulModB _ _ _ _ _ _) (.seq (obl_addModB _ _ _ _)
      (obl_seqs (.prim _) (by prims_tac))))

theorem run_mulAddModPre (W C A B Q : List Bool) :
    run mulAddModPre (ofList [W, C, A, B, Q]) =
      ofList [[], false :: false :: C, false :: false :: A, B, false :: false :: Q] := by
  funext i
  fin_cases i <;> simp [mulAddModPre, run_prim, Prim.apply]

/-- **Correctness of the program.** -/
theorem run_mulAddModP (W : List Bool) {w c a b q : ℕ} (hc : c < q) (ha : a < q)
    (hb : b < 2 ^ w) (hq : q < 2 ^ w) :
    run mulAddModP (ofList [W, Component.bitsBE w c, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w q]) =
      ofList [Component.bitsBE w ((c + a * b) % q)] := by
  rw [mulAddModP, run_seq, run_mulAddModPre, run_seq]
  set C := false :: false :: Component.bitsBE w c
  set A := false :: false :: Component.bitsBE w a
  set Q := false :: false :: Component.bitsBE w q
  have hCv : bitsVal C = c := bitsVal_pad_bitsBE (hc.trans hq)
  have hAv : bitsVal A = a := bitsVal_pad_bitsBE (ha.trans hq)
  have hQv : bitsVal Q = q := bitsVal_pad_bitsBE hq
  -- the product
  obtain ⟨R, hRl, hRv, hrun⟩ := run_mulModB (r := 5) (a := 2) (b := 3) (q := 4) (c := 6) (n := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ofList [[], C, A, Component.bitsBE w b, Q] : Store 8) (m := w + 1)
    (by simp [A]) (by simp [Q]) (by simp [hQv, pow_succ]; omega) (by simp [hAv, hQv, ha])
    (by simp) (by simp)
  have hs₂ : Function.update (Function.update (ofList [[], C, A, Component.bitsBE w b, Q] : Store 8) 5 R)
      3 [] = ofList [[], C, A, [], Q, R] := by
    funext i; fin_cases i <;> simp
  rw [hrun, hs₂, run_seq]
  simp only [ofList_apply, show ((3 : Fin 8) : ℕ) = 3 from rfl, show ((2 : Fin 8) : ℕ) = 2 from rfl,
    show ((4 : Fin 8) : ℕ) = 4 from rfl, List.getD_cons_succ, List.getD_cons_zero, hAv, hQv,
    bitsVal_bitsBE, Nat.mod_eq_of_lt hb] at hRv
  -- the sum
  obtain ⟨r, hrl, hrv, hrun'⟩ := run_addModB (x := 1) (y := 5) (q := 4) (c := 6) (by decide)
    (by decide) (by decide) (ofList [[], C, A, [], Q, R] : Store 8) (n := w + 1)
    (by simp [C]) (by simpa using hRl) (by simp [Q]) (by simp [hQv, pow_succ]; omega)
    (by simp [hCv, hQv, hc]) (by simp [hQv, hRv]; exact Nat.mod_lt _ (by omega))
  have hs₃ : Function.update (Function.update (ofList [[], C, A, [], Q, R] : Store 8) 6 []) 1 r =
      ofList [[], r, A, [], Q, R] := by
    funext i; fin_cases i <;> simp
  rw [hrun', hs₃]
  have hpost : run mulAddModPost (ofList [[], r, A, [], Q, R]) = ofList [r.tail.tail] := by
    funext i; fin_cases i <;> simp [mulAddModPost, run_prim, Prim.apply]
  rw [hpost]
  simp only [ofList_apply, show ((1 : Fin 8) : ℕ) = 1 from rfl, show ((5 : Fin 8) : ℕ) = 5 from rfl,
    show ((4 : Fin 8) : ℕ) = 4 from rfl, List.getD_cons_succ, List.getD_cons_zero, hCv, hQv,
    hRv] at hrv
  have hr : bitsVal r < 2 ^ w := by rw [hrv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hrl hr, hrv, Nat.add_mod_mod]

/-! ### The implementation -/

theorem canonStore_mulAddMod (w : ℕ) :
    canonStore MulAddMod 8 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0,
        Component.bitsBE w 0] := by
  rw [canonStore, show MulAddMod.zeroInputs [w] = [[0], [0], [0], [0]] by
    simp [Component.zeroInputs, MulAddMod, residueComponent, port, Size.eval]]
  exact inputStore_residue4 8 w 0 0 0 0

theorem maxLen_canonStore_mulAddMod (w : ℕ) : maxLen (canonStore MulAddMod 8 [w]) ≤ w := by
  rw [canonStore_mulAddMod]
  exact maxLen_ofList_le (by simp [size_le_self])

theorem exactTime_mulAddModP_bounds (w : ℕ) :
    w * (2 * w + 8) ≤ exactTime mulAddModP (canonStore MulAddMod 8 [w]) ∧
      exactTime mulAddModP (canonStore MulAddMod 8 [w]) ≤ 300 * (w + 5) ^ 2 := by
  constructor
  · rw [canonStore_mulAddMod, mulAddModP, exactTime_seq, exactTime_seq, run_mulAddModPre]
    have h := le_exactTime_mulModB (r := 5) (a := 2) (b := 3) (q := 4) (c := 6) (n := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (ofList [[], false :: false :: Component.bitsBE w 0, false :: false :: Component.bitsBE w 0,
        Component.bitsBE w 0, false :: false :: Component.bitsBE w 0] : Store 8)
    simp only [ofList_apply, show ((3 : Fin 8) : ℕ) = 3 from rfl,
      show ((2 : Fin 8) : ℕ) = 2 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      Component.length_bitsBE, List.length_cons] at h
    have : w * (2 * w + 8) = w * (2 * (w + 1 + 1) + 4) := by ring
    omega
  · refine (exactTime_le_timeBound mulAddModP coinFree_mulAddModP w _
      (maxLen_canonStore_mulAddMod w)).trans ?_
    have hM := timeBound_mulModB_le (k := 8) 5 2 3 4 6 7 (lenBound mulAddModPre w)
    simp only [mulAddModP, mulAddModPre, mulAddModPost, seqs, timeBound, lenBound, Prim.pad,
      Prim.grow, lenBound_mulModB, lenBound_addModB, timeBound_addModB, add_zero] at hM ⊢
    nlinarith

/-- The machine of `MulAddMod.columns`. -/
noncomputable abbrev MulAddMod.columnsMachine : ComponentMachine := componentMachine (relay MulAddMod mulAddModP)

theorem MulAddMod.columns_implements :
    MulAddMod.columnsMachine.Implements MulAddMod
      fun ps => exactTime (relay MulAddMod mulAddModP) (canonStore MulAddMod 8 ps) :=
  implements_componentMachine MulAddMod mulAddModP wf_mulAddModP coinFree_mulAddModP obl_mulAddModP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, c, a, b, q, rfl, rfl, -, -, hb, hq, -, hc, ha, -⟩ := admissible_residue4 h
      rw [show MulAddMod.meaning [w] [[c], [a], [b], [q]] [] = [[(c + a * b) % q]] by
        simp [MulAddMod, residueComponent, arg, List.range_succ]]
      unfold MulAddMod
      rw [inputStore_residue4, run_mulAddModP _ hc ha hb hq, outputStore_residue1]

theorem MulAddMod.shaped : MulAddMod.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, t, q, rfl, rfl, -, -, -, hq, hpos, -, -, -⟩ := admissible_residue4 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [MulAddMod, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`MulAddMod` on column primitives**, in `Θ(w²)` steps. -/
def MulAddMod.columns : Impl MulAddMod :=
  columnsImpl MulAddMod MulAddMod.shaped mulAddModP ("w" * "w") MulAddMod.columns_implements rfl
    ⟨8000, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ := eq_singleton_of_length hps
    have h := exactTime_mulAddModP_bounds w
    have he : ((("w" : Size) * "w").eval 0 (MulAddMod.env [w])) = w * w := eval_ww w
    rw [he]
    have hw := Nat.le_mul_self w
    constructor
    · nlinarith [h.2]
    · nlinarith [h.1]⟩

end SigabaNeo.Circuit.Word
