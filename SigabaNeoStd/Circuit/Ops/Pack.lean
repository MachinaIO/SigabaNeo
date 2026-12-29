import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Basic

/-!
# `Pack` on column primitives

The output word of `Pack⟨n, w⟩` is its input word: `n w` bits read as `n` words of `w` bits. On
three tapes (`0` `n`, `1` `w`, `2` `x`) the program moves `x` to tape `0` and clears the others:
three primitives, `Θ(n w + log n + log w)` steps.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace PackTM

/-- Copy `x` to tape `0`, clear tapes `1` and `2`. -/
def prog : Prog 3 := .seq (.prim (.copy 0 2)) (.seq (.prim (.clear 1)) (.prim (.clear 2)))

theorem wf : prog.WF := ⟨trivial, trivial, trivial⟩
theorem coinFree : prog.CoinFree := rfl
theorem noGrow : prog.NoGrow := rfl

theorem obp : ObP ∅ prog := by obp_tac

theorem inputStore_eq (n w : ℕ) (xs : List (List ℕ)) :
    Pack.inputStore 3 [n, w] xs =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
        (xs.getD 0 []).flatMap (Component.bitsBE 1)] := by
  funext i
  match xs with
  | [] => fin_cases i <;> simp [Component.inputStore, Component.words, Pack, pt]
  | x :: xs => fin_cases i <;> simp [Component.inputStore, Component.words, Pack, pt, Component.env, Size.eval]

theorem run_prog (A B C : List Bool) : run prog (ofList [A, B, C] : Tape.Store 3) = ofList [C] := by
  funext i
  fin_cases i <;> simp [prog, run_prim, Prim.apply]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Pack.Admissible ps xs) :
    ∃ n w x, ps = [n, w] ∧ xs = [x] ∧ x.length = n * w ∧ ∀ y ∈ x, y < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [x], _, _ =>
    simp only [Pack, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    refine ⟨n, w, x, rfl, rfl, ?_, ?_⟩
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1
    · simpa [Size.eval] using hsh.2

theorem implements :
    (toComponent (progM (relay Pack prog))).Implements Pack
      fun ps => exactTime (relay Pack prog) (canon Pack 3 ps) :=
  implements_prog Pack prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨n, w, x, rfl, rfl, hl, hx⟩ := admissible h
    rw [inputStore_eq, run_prog]
    have e : Pack.meaning [n, w] [x] [] = [chunks n w (natsToBits x)] := rfl
    have ho : Pack.outputStore0 3 [n, w] [chunks n w (natsToBits x)] =
        ofList [unchunk w (chunks n w (natsToBits x))] := by
      funext i
      fin_cases i <;> simp [Component.outputStore0, Component.words, Pack, pt, Component.env, Size.eval, List.lookup,
        unchunk]
    rw [e, ho, unchunk_chunks_of_length (by rw [length_natsToBits, hl]), List.getD_cons_zero,
      flatMap_bitsBE_one hx]

/-! ### Running time -/

/-- The longest word at the start. -/
def M (n w : ℕ) : ℕ := max (max (Nat.size n) (Nat.size w)) (n * w)

theorem canon_eq (n w : ℕ) :
    canon Pack 3 [n, w] = ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate (n * w) 0).flatMap (Component.bitsBE 1)] := by
  rw [canon, inputStore_eq]
  simp [Component.zeroInputs, Pack, pt, Component.env, Size.eval, List.lookup]

theorem maxLen_canon (n w : ℕ) : maxLen (canon Pack 3 [n, w]) = M n w := by
  rw [canon_eq]
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Component.length_bitsBE, List.length_flatMap, List.map_replicate, List.sum_replicate, smul_eq_mul,
      mul_one, M]
    omega
  · have h0 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate (n * w) 0).flatMap (Component.bitsBE 1)] 0
    have h1 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate (n * w) 0).flatMap (Component.bitsBE 1)] 1
    have h2 := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      (List.replicate (n * w) 0).flatMap (Component.bitsBE 1)] 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, Component.length_bitsBE, List.length_flatMap, List.map_replicate,
      List.sum_replicate, smul_eq_mul, mul_one] at h0 h1 h2
    simp only [M]
    omega

theorem steps_bounds (n w : ℕ) :
    2 * M n w + 3 ≤ exactTime prog (canon Pack 3 [n, w]) ∧
      exactTime prog (canon Pack 3 [n, w]) ≤ 6 * M n w + 9 := by
  constructor
  · have := le_exactTime_seq_left (.prim (.copy 0 2)) (.seq (.prim (.clear 1)) (.prim (.clear 2)))
      (canon Pack 3 [n, w])
    simp only [exactTime, maxLen_canon, Prim.pad] at this ⊢
    exact this.trans (by simp [prog, exactTime, maxLen_canon, Prim.pad])
  · refine (exactTime_le_cnt prog _ (maxLe_of_noGrow prog noGrow _ (maxLen_canon n w).le)).trans ?_
    simp [prog, cnt, Prim.pad]
    omega

end PackTM

/-- **`Pack` on column primitives**, `Θ(n w + log n + log w)` steps. -/
def Pack.tm : Impl Pack :=
  progImpl Pack Pack.shaped PackTM.prog (.add (.mul "n" "w") (.add (.clog2 "n") (.clog2 "w")))
    PackTM.implements rfl
    ⟨20, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have h := PackTM.steps_bounds n w
      have hs : ∀ x, Nat.clog 2 x ≤ Nat.size x := clog_le_size
      have hs' : ∀ x, Nat.size x ≤ Nat.clog 2 x + 1 := size_le_clog
      have e1 : Pack.env [n, w] "n" = n := rfl
      have e2 : Pack.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2]
      simp only [PackTM.M] at h
      have := hs n; have := hs w; have := hs' n; have := hs' w
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
