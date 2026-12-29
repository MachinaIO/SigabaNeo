import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Basic

/-!
# `Unpack` on column primitives

The output word of `Unpack⟨n, w⟩` is its input word: `n` words of `w` bits read as `n w` bits. On
three tapes (`0` `n`, `1` `w`, `2` `y`) the program moves `y` to tape `0` and clears the others:
three primitives, `Θ(n w + log n + log w)` steps.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace UnpackTM

/-- Copy `y` to tape `0`, clear tapes `1` and `2`. -/
def prog : Prog 3 := .seq (.prim (.copy 0 2)) (.seq (.prim (.clear 1)) (.prim (.clear 2)))

theorem wf : prog.WF := ⟨trivial, trivial, trivial⟩
theorem coinFree : prog.CoinFree := rfl
theorem noGrow : prog.NoGrow := rfl

theorem obp : ObP ∅ prog := by obp_tac

theorem inputStore_eq (n w : ℕ) (xs : List (List ℕ)) :
    Unpack.inputStore 3 [n, w] xs =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
        (xs.getD 0 []).flatMap (Component.bitsBE w)] := by
  funext i
  match xs with
  | [] => fin_cases i <;> simp [Component.inputStore, Component.words, Unpack, pt]
  | x :: xs => fin_cases i <;> simp [Component.inputStore, Component.words, Unpack, pt, Component.env, Size.eval, List.lookup]

theorem run_prog (A B C : List Bool) : run prog (ofList [A, B, C] : Tape.Store 3) = ofList [C] := by
  funext i
  fin_cases i <;> simp [prog, run_prim, Prim.apply]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Unpack.Admissible ps xs) :
    ∃ n w y, ps = [n, w] ∧ xs = [y] ∧ y.length = n := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [y], _, _ =>
    simp only [Unpack, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    exact ⟨n, w, y, rfl, rfl, by simpa [Component.env, Size.eval, List.lookup] using hsh.1⟩

theorem implements :
    (toComponent (progM (relay Unpack prog))).Implements Unpack
      fun ps => exactTime (relay Unpack prog) (canon Unpack 3 ps) :=
  implements_prog Unpack prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨n, w, y, rfl, rfl, hl⟩ := admissible h
    rw [inputStore_eq, run_prog]
    have e : Unpack.meaning [n, w] [y] [] =
        [fit (n * w) (bitsToNats (unchunk w y))] := rfl
    have ho : Unpack.outputStore0 3 [n, w] [fit (n * w) (bitsToNats (unchunk w y))] =
        ofList [(fit (n * w) (bitsToNats (unchunk w y))).flatMap (Component.bitsBE 1)] := by
      funext i
      fin_cases i <;> simp [Component.outputStore0, Component.words, Unpack, pt, Size.eval]
    rw [e, ho, fit_of_length (by simp [bitsToNats, length_unchunk, hl]), flatMap_bitsToNats,
      List.getD_cons_zero]
    rfl

/-! ### Running time -/

/-- The longest word at the start. -/
def M (n w : ℕ) : ℕ := max (max (Nat.size n) (Nat.size w)) (n * w)

theorem canon_eq (n w : ℕ) :
    canon Unpack 3 [n, w] = ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate n 0).flatMap (Component.bitsBE w)] := by
  rw [canon, inputStore_eq]
  simp [Component.zeroInputs, Unpack, pt, Component.env, Size.eval]

theorem maxLen_canon (n w : ℕ) : maxLen (canon Unpack 3 [n, w]) = M n w := by
  rw [canon_eq]
  have hl : ((List.replicate n 0).flatMap (Component.bitsBE w)).length = n * w := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Component.length_bitsBE, hl, M]
    omega
  · have h0 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate n 0).flatMap (Component.bitsBE w)] 0
    have h1 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate n 0).flatMap (Component.bitsBE w)] 1
    have h2 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate n 0).flatMap (Component.bitsBE w)] 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, Component.length_bitsBE, hl] at h0 h1 h2
    simp only [M]
    omega

theorem steps_bounds (n w : ℕ) :
    2 * M n w + 3 ≤ exactTime prog (canon Unpack 3 [n, w]) ∧
      exactTime prog (canon Unpack 3 [n, w]) ≤ 6 * M n w + 9 := by
  constructor
  · have := le_exactTime_seq_left (.prim (.copy 0 2)) (.seq (.prim (.clear 1)) (.prim (.clear 2)))
      (canon Unpack 3 [n, w])
    simp only [exactTime, maxLen_canon, Prim.pad] at this ⊢
    exact this.trans (by simp [prog, exactTime, maxLen_canon, Prim.pad])
  · refine (exactTime_le_cnt prog _ (maxLe_of_noGrow prog noGrow _ (maxLen_canon n w).le)).trans ?_
    simp [prog, cnt, Prim.pad]
    omega

end UnpackTM

/-- **`Unpack` on column primitives**, `Θ(n w + log n + log w)` steps. -/
def Unpack.tm : Impl Unpack :=
  progImpl Unpack Unpack.shaped UnpackTM.prog (.add (.mul "n" "w") (.add (.clog2 "n") (.clog2 "w")))
    UnpackTM.implements rfl
    ⟨20, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have h := UnpackTM.steps_bounds n w
      have hs : ∀ x, Nat.clog 2 x ≤ Nat.size x := clog_le_size
      have hs' : ∀ x, Nat.size x ≤ Nat.clog 2 x + 1 := size_le_clog
      have e1 : Unpack.env [n, w] "n" = n := rfl
      have e2 : Unpack.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2]
      simp only [UnpackTM.M] at h
      have := hs n; have := hs w; have := hs' n; have := hs' w
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
