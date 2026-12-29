import SigabaNeoStd.Circuit.WordImpl.Basic

/-!
# `AddMod` on column primitives

`AddMod.columns`: `(a + b) mod q` in `Θ(w)` steps, by a fixed sequence of column primitives on
five tapes (`0` the parameter `w`, then the output; `1` `a`; `2` `b`; `3` `q`; `4` scratch):

1. clear the parameter; pad `a`, `b` and `q` with two leading zeros (`w + 2` bits);
2. `a := a + b` (no overflow), clear `b`;
3. `a := a mod q` by the conditional subtraction `condSub` (`a + b < 2 q`);
4. clear `q`, drop the two leading zeros of the result and move it to tape `0`.

Every primitive sweeps words of at most `w + 2` bits, and the only bit branch is the balanced one of
`condSub`, so the program is oblivious and takes `Θ(w)` steps on every admissible input.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-! ### The program -/

/-- Pad `a`, `b`, `q` to `w + 2` bits and add `b` into `a`. -/
def addModPre : Prog 5 :=
  seqs (prim (.clear 0)) [prim (.cons 1 false), prim (.cons 1 false), prim (.cons 2 false),
    prim (.cons 2 false), add 1 2, prim (.clear 2), prim (.cons 3 false), prim (.cons 3 false)]

/-- Clear `q`, drop the padding of the result and move it to tape `0`. -/
def addModPost : Prog 5 :=
  seqs (prim (.clear 3)) [prim (.tail 1), prim (.tail 1), prim (.copy 0 1), prim (.clear 1)]

/-- `AddMod` on five tapes. -/
def addModP : Prog 5 := seq addModPre (seq (condSub 1 3 4) addModPost)

theorem wf_addModP : addModP.WF :=
  ⟨wf_seqs (by trivial) (by prims_tac), wf_condSub _ _ _, wf_seqs (by trivial) (by prims_tac)⟩

theorem coinFree_addModP : addModP.CoinFree := rfl

theorem obl_addModP : addModP.Obl :=
  .seq (obl_seqs (.prim _) (by prims_tac))
    (.seq (obl_condSub _ _ _) (obl_seqs (.prim _) (by prims_tac)))

theorem run_addModPre (W A B Q : List Bool) :
    run addModPre (ofList [W, A, B, Q]) =
      ofList [[], (carryOp addBit (false :: false :: A) (false :: false :: B)).2, [],
        false :: false :: Q] := by
  funext i
  fin_cases i <;> simp [addModPre, run_prim, Prim.apply]

theorem run_addModPost (s : Store 5) (r : List Bool) (h2 : s 2 = []) :
    run addModPost (Function.update (Function.update s 4 []) 1 r) = ofList [r.tail.tail] := by
  funext i
  fin_cases i <;> simp [addModPost, run_prim, Prim.apply, h2]

/-- **Correctness of the program.** -/
theorem run_addModP (W : List Bool) {w a b q : ℕ} (ha : a < q) (hb : b < q) (hq : q < 2 ^ w) :
    run addModP (ofList [W, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w q]) =
      ofList [Component.bitsBE w ((a + b) % q)] := by
  rw [addModP, run_seq, run_addModPre, run_seq]
  set s₁ : Store 5 := ofList [[], (carryOp addBit (false :: false :: Component.bitsBE w a)
    (false :: false :: Component.bitsBE w b)).2, [], false :: false :: Component.bitsBE w q] with hs₁
  have h1 : bitsVal (s₁ 1) = a + b := by
    simp only [hs₁]
    show bitsVal (carryOp addBit _ _).2 = _
    rw [bitsVal_carryOp_add (by simp), bitsVal_pad_bitsBE (by omega), bitsVal_pad_bitsBE (by omega)]
    rw [bitsVal_pad_bitsBE (by omega), bitsVal_pad_bitsBE (by omega)]
    simp only [List.length_cons, Component.length_bitsBE, pow_succ]
    omega
  have h3 : bitsVal (s₁ 3) = q := bitsVal_pad_bitsBE hq
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub (t := 1) (q := 3) (c := 4) (by decide) (by decide)
    (by decide) s₁ (n := w + 1) (by simp [hs₁]) (by simp [hs₁])
    (by rw [h3, pow_succ]; omega) (by rw [h1, h3]; omega)
  rw [hrun, run_addModPost _ _ rfl]
  rw [h1, h3] at hrv
  have hr : bitsVal r < 2 ^ w := by rw [hrv]; exact (Nat.mod_lt _ (by omega)).trans hq
  rw [tail_tail_eq_bitsBE hrl hr, hrv]

/-! ### The implementation -/

theorem canonStore_addMod (w : ℕ) :
    canonStore AddMod 5 [w] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0, Component.bitsBE w 0, Component.bitsBE w 0] := by
  rw [canonStore, show AddMod.zeroInputs [w] = [[0], [0], [0]] by
    simp [Component.zeroInputs, AddMod, residueComponent, port, Size.eval]]
  exact inputStore_residue3 5 w 0 0 0

theorem maxLen_canonStore_addMod (w : ℕ) : maxLen (canonStore AddMod 5 [w]) = w := by
  rw [canonStore_addMod]
  refine le_antisymm ((maxLen_le_iff _ _).mpr fun i => ?_) ?_
  · have : Nat.size w ≤ w := Nat.size_le.mpr (Nat.lt_two_pow_self)
    fin_cases i <;> simp [this]
  · have := length_le_maxLen (ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w 0,
      Component.bitsBE w 0, Component.bitsBE w 0] : Store 5) 1
    simpa using this

theorem exactTime_addModP_bounds (w : ℕ) :
    2 * w + 3 ≤ exactTime addModP (canonStore AddMod 5 [w]) ∧
      exactTime addModP (canonStore AddMod 5 [w]) ≤ 400 * (w + 1) := by
  constructor
  · have h := le_exactTime_seq_left addModPre (seq (condSub 1 3 4) addModPost)
      (canonStore AddMod 5 [w])
    have h' : exactTime (prim (.clear 0)) (canonStore AddMod 5 [w]) ≤
        exactTime addModPre (canonStore AddMod 5 [w]) := le_exactTime_seq_left _ _ _
    rw [exactTime_prim, maxLen_canonStore_addMod] at h'
    simp only [Prim.pad] at h'
    exact h'.trans h
  · refine (exactTime_le_timeBound addModP coinFree_addModP w _
      (maxLen_canonStore_addMod w).le).trans ?_
    simp only [addModP, addModPre, addModPost, condSub, seqs, timeBound, lenBound, Prim.pad,
      Prim.grow, Prog.add, Prog.sub, max_self, add_zero]
    linarith

/-- The machine of `AddMod.columns`. -/
noncomputable abbrev AddMod.columnsMachine : ComponentMachine := componentMachine (relay AddMod addModP)

theorem AddMod.columns_implements :
    AddMod.columnsMachine.Implements AddMod fun ps => exactTime (relay AddMod addModP) (canonStore AddMod 5 ps) :=
  implements_componentMachine AddMod addModP wf_addModP coinFree_addModP obl_addModP
    (fun _ => rfl) (by decide) fun ps xs h => by
      obtain ⟨w, a, b, q, rfl, rfl, -, -, hq, -, ha, hb⟩ := admissible_residue3 h
      rw [show AddMod.meaning [w] [[a], [b], [q]] [] = [[(a + b) % q]] by
        simp [AddMod, residueComponent, arg, List.range_succ]]
      unfold AddMod
      rw [inputStore_residue3, run_addModP _ ha hb hq, outputStore_residue1]

theorem AddMod.shaped : AddMod.OutputsShaped := by
  intro ps xs hx _ _
  obtain ⟨w, a, b, q, rfl, rfl, -, -, hq, hpos, -, -⟩ := admissible_residue3 hx
  have lt (x : ℕ) : x % q < 2 ^ w := (Nat.mod_lt x hpos).trans hq
  simp [AddMod, Component.Shaped, residueComponent, Component.env, port, arg, List.range_succ, List.lookup, Size.eval, lt]

/-- **`AddMod` on column primitives**, in `Θ(w)` steps. -/
def AddMod.columns : Impl AddMod :=
  columnsImpl AddMod AddMod.shaped addModP ("w") AddMod.columns_implements rfl
    ⟨400, by norm_num, fun ps hps => by
    obtain ⟨w, rfl⟩ : ∃ w, ps = [w] := by
      match ps, hps with
      | [w], _ => exact ⟨w, rfl⟩
    have h := exactTime_addModP_bounds w
    have he : (("w" : Size).eval 0 (AddMod.env [w])) = w := by
      simp [Component.env, AddMod, residueComponent, Size.eval]
    rw [he]
    constructor <;> omega⟩

end SigabaNeo.Circuit.Word
