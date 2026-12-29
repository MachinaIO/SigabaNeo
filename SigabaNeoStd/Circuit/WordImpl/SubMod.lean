import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `SubMod` on column primitives

`SubMod.columns`: `(a + q - b) mod q` in `Θ(w)` steps, on five tapes (`0` the parameter `w`, then
the output; `1` `a`; `2` `b`; `3` `q`; `4` scratch): pad `a`, `b`, `q` to `w + 2` bits, the block
`subModB` (`a := a + q`, `a := a - b`, then the conditional subtraction), then clear and unpad.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- Clear the parameter and pad `a`, `b`, `q`. -/
def subModPre : Prog 5 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 2 false),
    prim (.cons 2 false), prim (.cons 3 false), prim (.cons 3 false)]

/-- Clear `b` and `q`, drop the padding of the result and move it to tape `0`. -/
def subModPost : Prog 5 :=
  seqs (prim (.clear 2)) [prim (.clear 3), prim (.tail 1), prim (.tail 1), prim (.copy 0 1),
    prim (.clear 1)]

/-- `SubMod` on five tapes. -/
def subModP : Prog 5 := seq subModPre (seq (subModB 1 2 3 4) subModPost)

theorem wf_subModP : subModP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_subModB _ _ _ _, wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_subModP : subModP.CoinFree := rfl

theorem obl_subModP : subModP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_subModB _ _ _ _) (obl_seqs (.prim _) (by prims_tac)))

theorem run_subModPre (W A B Q : List Bool) :
    run subModPre (ofList [W, A, B, Q]) =
      ofList [[], false :: false :: A, false :: false :: B, false :: false :: Q] := by
  funext i
  fin_cases i <;> simp [subModPre, run_prim, Prim.apply]

theorem run_subModPost (s : Store 5) (r : List Bool) :
    run subModPost (Function.update (Function.update s 4 []) 1 r) = ofList [r.tail.tail] := by
  funext i
  fin_cases i <;> simp [subModPost, run_prim, Prim.apply]

/-- **Correctness of the program.** -/
theorem run_subModP (W : List Bool) {w a b q : ℕ} (ha : a < q) (hb : b < q) (hq : q < 2 ^ w) :
    run subModP (ofList [W, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w q]) =
      ofList [Component.bitsBE w ((a + q - b) % q)] := by
  rw [subModP, run_seq, run_subModPre, run_seq]
  obtain ⟨r, hrl, hrv, hrun⟩ := run_subModB (x := 1) (y := 2) (q := 3) (c := 4) (by decide)
    (by decide) (by decide) (by decide)
    (ofList [[], false :: false :: Component.bitsBE w a, false :: false :: Component.bitsBE w b,
      false :: false :: Component.bitsBE w q] : Store 5) (n := w + 1)
    (by simp) (by simp) (by simp) (by simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hq, pow_succ]; omega)
    (by simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (ha.trans hq), ha])
    (by simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (hb.trans hq), hb])
  rw [hrun, run_subModPost]
  simp only [ofList_apply, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((2 : Fin 5) : ℕ) = 2 from rfl,
    show ((1 : Fin 5) : ℕ) = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero, bitsVal_pad_bitsBE (ha.trans hq), bitsVal_pad_bitsBE (hb.trans hq),
    bitsVal_pad_bitsBE hq] at hrv
  have hr : bitsVal r < 2 ^ w := by rw [hrv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hrl hr, hrv]

/-! ### The implementation -/

theorem canonStore_subMod (w : ℕ) :
    canonStore SubMod 5 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0] := by
  rw [canonStore, show SubMod.zeroInputs [w] = [[0], [0], [0]] by
    simp [Component.zeroInputs, SubMod, residueComponent, port, Size.eval]]
  exact inputStore_residue3 5 w 0 0 0

theorem maxLen_canonStore_subMod (w : ℕ) : maxLen (canonStore SubMod 5 [w]) = w := by
  rw [canonStore_subMod]
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp [size_le_self]
  · have := length_le_maxLen (ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0,
      Component.bitsBE w 0, Component.bitsBE w 0] : Store 5) 1
    simpa using this

theorem exactTime_subModP_bounds (w : ℕ) :
    2 * w + 3 ≤ exactTime subModP (canonStore SubMod 5 [w]) ∧
      exactTime subModP (canonStore SubMod 5 [w]) ≤ 400 * (w + 1) := by
  constructor
  · have h := le_exactTime_seq_left subModPre (seq (subModB 1 2 3 4) subModPost)
      (canonStore SubMod 5 [w])
    have h' : exactTime (prim (.clear 0)) (canonStore SubMod 5 [w]) ≤
        exactTime subModPre (canonStore SubMod 5 [w]) := le_exactTime_seq_left _ _ _
    rw [exactTime_prim, maxLen_canonStore_subMod] at h'
    simp only [Prim.pad] at h'
    exact h'.trans h
  · refine (exactTime_le_timeBound subModP coinFree_subModP w _
      (maxLen_canonStore_subMod w).le).trans ?_
    simp only [subModP, subModPre, subModPost, seqs, timeBound, lenBound, Prim.pad,
      Prim.grow, lenBound_subModB, timeBound_subModB, add_zero]
    linarith

/-- The machine of `SubMod.columns`. -/
noncomputable abbrev SubMod.columnsMachine : ComponentMachine := componentMachine (relay SubMod subModP)

theorem SubMod.columns_implements :
    SubMod.columnsMachine.Implements SubMod fun ps => exactTime (relay SubMod subModP) (canonStore SubMod 5 ps) :=
  implements_componentMachine SubMod subModP wf_subModP coinFree_subModP obl_subModP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, a, b, q, rfl, rfl, -, -, hq, -, ha, hb⟩ := admissible_residue3 h
      rw [show SubMod.meaning [w] [[a], [b], [q]] [] = [[(a + q - b) % q]] by
        simp [SubMod, residueComponent, arg, List.range_succ]]
      unfold SubMod
      rw [inputStore_residue3, run_subModP _ ha hb hq, outputStore_residue1]

theorem SubMod.shaped : SubMod.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, q, rfl, rfl, -, -, hq, hpos, -, -⟩ := admissible_residue3 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [SubMod, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`SubMod` on column primitives**, in `Θ(w)` steps. -/
def SubMod.columns : Impl SubMod :=
  columnsImpl SubMod SubMod.shaped subModP ("w") SubMod.columns_implements rfl
    ⟨400, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ := eq_singleton_of_length hps
    have h := exactTime_subModP_bounds w
    have he : (("w" : Size).eval 0 (SubMod.env [w])) = w := eval_w w
    rw [he]
    constructor <;> omega⟩

end SigabaNeo.Circuit.Word
