import PE.RingBTVW.TableFront
import SigabaNeoStd.Machines.Prog.FramedKit
import SigabaNeoStd.Machines.Prog.FrameMatch
import SigabaNeoStd.Machines.Prog.Lookup
import SigabaNeoStd.Machines.Prog.LoadB
import SigabaNeoStd.Machines.Prog.StraightSize
import SigabaNeoStd.Machines.Prog.FamilyCost

/-!
# The KeyGen guard on table words

`guardMachine S n L` reads a KeyGen request `encodeTuple [header, msk, C]` of at most `L` bits,
rewrites the predicate field by `prep` and outputs `true :: encodeTuple [header, msk, prep C]`
when the rewritten word fits `predicateBound`, that is when `C` is a table word; it outputs the
empty word otherwise (`guardMachine_run`). Composed with `Machine.andThenGuard`, the public key
sampler only ever sees predicate words.
-/

namespace AdvancedEncryption.RingBTVW.TableFront

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog LayerProgram Turing

/-- Frame the three fields and concatenate them on tape `0`, then prefix `true`. -/
def rebuildP : Prog 8 :=
  .seq (map ![3,4,5] frP) <| .seq (map ![6,4,5] frP) <| .seq (map ![7,4,5] frP) <|
  .seq (map ![0,3,4] catP) <| .seq (map ![0,6,4] catP) <| .seq (map ![0,7,4] catP)
    (.prim (.cons 0 true))

/-- Read the three fields into tapes `3`, `6`, `7`, rewrite the last one and measure it on `4`. -/
def readP (S n : ℕ) : Prog 8 :=
  .seq (map ![0,3,4,5] unfrP) <| .seq (map ![0,6,4,5] unfrP) <| .seq (map ![0,7,4,5] unfrP) <|
  .seq (.prim (.clear 0)) <| .seq (prepP S n 7 4 5) <| .seq (.prim (.copy 4 7))
    (tailsP 4 (predicateBound S n))

/-- The guard program: the request length, then the rewritten predicate length. -/
def guardP (S n L : ℕ) : Prog 8 :=
  .seq (.prim (.copy 2 0)) <| .seq (tailsP 2 L) <|
    .ifBlank 2 (.seq (readP S n) (.ifBlank 4 rebuildP (.prim (.clear 0)))) (.prim (.clear 0))

/-- The KeyGen guard. -/
noncomputable def guardMachine (S n L : ℕ) : Machine :=
  (XProg.prog (guardP S n L)).toMachineB 0 0 L

/-! ### Certificates -/

theorem rebuildP_wf : rebuildP.WF :=
  ⟨WF.map (by decide) wf_frP, WF.map (by decide) wf_frP, WF.map (by decide) wf_frP,
    WF.map (by decide) wf_catP, WF.map (by decide) wf_catP, WF.map (by decide) wf_catP, trivial⟩

theorem readP_wf (S n : ℕ) : (readP S n).WF :=
  ⟨WF.map (by decide) wf_unfrP, WF.map (by decide) wf_unfrP, WF.map (by decide) wf_unfrP,
    trivial, prepP_wf .., trivial, wf_tailsP ..⟩

theorem guardP_wf (S n L : ℕ) : (guardP S n L).WF :=
  ⟨trivial, wf_tailsP .., ⟨readP_wf .., rebuildP_wf, trivial⟩, trivial⟩

theorem guardP_coinFree (S n L : ℕ) : (guardP S n L).CoinFree := by
  have u := coinFree_mapP (![0,3,4,5] : Fin 4 → Fin 8) coinFree_unfrP
  have u₂ := coinFree_mapP (![0,6,4,5] : Fin 4 → Fin 8) coinFree_unfrP
  have u₃ := coinFree_mapP (![0,7,4,5] : Fin 4 → Fin 8) coinFree_unfrP
  have f₁ := coinFree_mapP (![3,4,5] : Fin 3 → Fin 8) coinFree_frP
  have f₂ := coinFree_mapP (![6,4,5] : Fin 3 → Fin 8) coinFree_frP
  have f₃ := coinFree_mapP (![7,4,5] : Fin 3 → Fin 8) coinFree_frP
  have c₁ := coinFree_mapP (![0,3,4] : Fin 3 → Fin 8) coinFree_catP
  have c₂ := coinFree_mapP (![0,6,4] : Fin 3 → Fin 8) coinFree_catP
  have c₃ := coinFree_mapP (![0,7,4] : Fin 3 → Fin 8) coinFree_catP
  have p := prepP_coinFree (k := 8) (q := 7) (a := 4) (b := 5) S n
  have t₁ := coinFree_tailsP (2 : Fin 8) L
  have t₂ := coinFree_tailsP (4 : Fin 8) (predicateBound S n)
  simp only [CoinFree] at *
  simp [guardP, readP, rebuildP, coinFreeB, u, u₂, u₃, f₁, f₂, f₃, c₁, c₂, c₃, p, t₁, t₂]

/-! ### The run on a request -/

section Run

variable (S n : ℕ)

private theorem readP_run (h k w : List Bool) :
    (readP S n).run ![MultiTapeTM.frame h ++ (MultiTapeTM.frame k ++ MultiTapeTM.frame w),
        [], [], [], [], [], [], []] =
      ![[], [], [], h, (prep S n w).drop (predicateBound S n), [], k, prep S n w] := by
  simp only [readP, run_seq]
  rw [FramedKit.run_map_unfrP (u := ![0,3,4,5]) (by decide) _ h _ rfl rfl]
  rw [FramedKit.run_map_unfrP (u := ![0,6,4,5]) (by decide) _ k (MultiTapeTM.frame w)
    (by simp) (by simp)]
  rw [FramedKit.run_map_unfrP (u := ![0,7,4,5]) (by decide) _ w [] (by simp) (by simp)]
  rw [run_clear, run_prepP S n (by decide) (by decide) (by decide) _ (by simp) (by simp),
    run_copy, run_tailsP]
  funext i
  fin_cases i <;> simp [Function.update_apply]

private theorem run_map_catP {k : ℕ} {u : Fin 3 → Fin k} (hu : Function.Injective u)
    (s : Store k) :
    (map u catP).run s = Function.update (Function.update (Function.update s (u 0)
      (s (u 0) ++ s (u 1))) (u 1) []) (u 2) [] := by
  rw [run_map hu, run_catP (s ∘ u), extend_update hu, extend_update hu, extend_update hu,
    extend_comp_self]
  rfl

private theorem rebuildP_run (h k w : List Bool) :
    rebuildP.run ![[], [], [], h, [], [], k, w] =
      Function.update (![[], [], [], [], [], [], [], []] : Store 8) 0
        (true :: SigabaNeo.encodeTuple [h, k, w]) := by
  simp only [rebuildP, run_seq]
  rw [FramedKit.run_map_frP (u := ![3,4,5]) (by decide) _ (by simp)]
  rw [FramedKit.run_map_frP (u := ![6,4,5]) (by decide) _ (by simp [Function.update_apply])]
  rw [FramedKit.run_map_frP (u := ![7,4,5]) (by decide) _ (by simp [Function.update_apply])]
  rw [run_map_catP (by decide), run_map_catP (by decide), run_map_catP (by decide)]
  funext i
  fin_cases i <;> simp [Function.update_apply, encodeTuple_cons, encodeTuple_nil, run_prim,
    Prim.apply]

/-- **The guard on a request**: a request of at most `L` bits whose predicate is a table word is
passed on with the predicate rewritten; every other request is rejected. -/
theorem guardMachine_run (L : ℕ) (h k w : List Bool) :
    (guardMachine S n L).run (SigabaNeo.encodeTuple [h, k, w]) =
      PMF.pure (if (SigabaNeo.encodeTuple [h, k, w]).length ≤ L ∧
          (prep S n w).length ≤ predicateBound S n
        then true :: SigabaNeo.encodeTuple [h, k, prep S n w] else []) := by
  rw [guardMachine, XProg.run_toMachineB (.prog (guardP S n L)) (guardP_wf ..), XProg.law_prog,
    law_eq_run_of_coinFree _ (guardP_coinFree ..), PMF.pure_map]
  congr 1
  have shape : SigabaNeo.encodeTuple [h, k, w] =
      MultiTapeTM.frame h ++ (MultiTapeTM.frame k ++ MultiTapeTM.frame w) := by
    simp [encodeTuple_cons, encodeTuple_nil]
  generalize hx : SigabaNeo.encodeTuple [h, k, w] = x
  rw [hx] at shape
  simp only [guardP, run_seq, run_copy, run_tailsP, run_ifBlank, Function.update_self,
    show ∀ y, inputStore (0 : Fin 8) y 0 = y from fun y => by simp [inputStore]]
  by_cases len : x.length ≤ L
  · have take : x.take (L+1) = x := List.take_of_length_le (by omega)
    have drop : (x.take (L+1)).drop L = [] := by rw [take]; exact List.drop_eq_nil_of_le len
    rw [if_pos drop]
    have start : Function.update (Function.update (inputStore (0 : Fin 8) (x.take (L+1))) 2
        (x.take (L+1))) 2 ((x.take (L+1)).drop L) =
        ![MultiTapeTM.frame h ++ (MultiTapeTM.frame k ++ MultiTapeTM.frame w),
          [], [], [], [], [], [], []] := by
      rw [drop, take, shape]
      funext i
      fin_cases i <;> simp [inputStore, Function.update_apply]
    rw [start, readP_run]
    by_cases fits : (prep S n w).length ≤ predicateBound S n
    · have blank : (prep S n w).drop (predicateBound S n) = [] := List.drop_eq_nil_of_le fits
      have four : (![[], [], [], h, (prep S n w).drop (predicateBound S n), [], k, prep S n w] :
          Store 8) = ![[], [], [], h, [], [], k, prep S n w] := by rw [blank]
      rw [four, if_pos (And.intro len fits)]
      simp only [Matrix.cons_val, ite_true]
      rw [rebuildP_run]
      simp
    · have long : (prep S n w).drop (predicateBound S n) ≠ [] := by
        intro e; exact fits (List.drop_eq_nil_iff.mp e)
      simp [long, fits]
  · have long : (x.take (L+1)).drop L ≠ [] := by
      intro e
      have := List.drop_eq_nil_iff.mp e
      simp at this
      omega
    simp [long, len]

end Run

/-! ### Cost -/

section Cost

theorem ubp_of_loopFree {k : ℕ} (p : Prog k) (hp : p.LoopFree) (M : ℕ) :
    UBP p M (p.pcount * (2 * (M + p.pcount) + 5)) (M + p.pcount) := fun ℓ hℓ =>
  ⟨timeBoundT_le_pcount p hp ℓ hℓ, lenBoundT_le_pcount p hp ℓ hℓ⟩

private theorem unfrT_le (M : ℕ) : unfrT M ≤ 30 * (M+1)^2 := by
  unfold unfrT; nlinarith

private theorem frT_le (M : ℕ) : frT M ≤ 30 * (M+1)^2 := by
  unfold frT; nlinarith

private theorem catT_le (M : ℕ) : catT M ≤ 30 * (M+1)^2 := by
  unfold catT revT; nlinarith

/-- The instructions of the rewriting step of the guard. -/
def guardCount (S n : ℕ) : ℕ := (prepP (k := 8) S n 7 4 5).pcount

private theorem sq_mono {a b : ℕ} (h : a ≤ b) : (a+1)^2 ≤ (b+1)^2 :=
  Nat.pow_le_pow_left (by omega) 2

set_option maxHeartbeats 2000000 in
/-- **The guard's clock and widths**, quadratic in the request bound, the rewriting program and
the predicate bound. -/
theorem guardP_ubp (S n L : ℕ) :
    let Z := 2000 * (L + guardCount S n + predicateBound S n + 2)
    UBP (guardP S n L) (L+1) (500 * (Z+1)^2) Z := by
  intro Z
  let M := L+1
  let P := guardCount S n
  let B := predicateBound S n
  let N := 2*(2*(2*M)) + P
  have zM : 8*(27*N+13)+1 ≤ Z := by dsimp only [Z, N, M, P, B]; omega
  have c₁ := ubp_prim0 (k := 8) (.copy 2 0) rfl M
  have t₁ := ubp_tailsP (2 : Fin 8) L M
  have u₁ := ubp_map_unfrP (![0,3,4,5] : Fin 4 → Fin 8) M
  have u₂ := ubp_map_unfrP (![0,6,4,5] : Fin 4 → Fin 8) (2*M)
  have u₃ := ubp_map_unfrP (![0,7,4,5] : Fin 4 → Fin 8) (2*(2*M))
  have z₀ := ubp_prim0 (k := 8) (.clear 0) rfl (2*(2*(2*M)))
  have pp := ubp_of_loopFree (prepP (k := 8) S n 7 4 5) (prepP_loopFree ..) (2*(2*(2*M)))
  have c₂ := ubp_prim0 (k := 8) (.copy 4 7) rfl (2*(2*(2*M)) + P)
  have t₂ := ubp_tailsP (4 : Fin 8) B (2*(2*(2*M)) + P)
  have f₁ := ubp_map_frP (![3,4,5] : Fin 3 → Fin 8) N
  have f₂ := ubp_map_frP (![6,4,5] : Fin 3 → Fin 8) (3*N+1)
  have f₃ := ubp_map_frP (![7,4,5] : Fin 3 → Fin 8) (3*(3*N+1)+1)
  have a₁ := ubp_map_catP (![0,3,4] : Fin 3 → Fin 8) (3*(3*(3*N+1)+1)+1)
  have a₂ := ubp_map_catP (![0,6,4] : Fin 3 → Fin 8) (2*(3*(3*(3*N+1)+1)+1))
  have a₃ := ubp_map_catP (![0,7,4] : Fin 3 → Fin 8) (2*(2*(3*(3*(3*N+1)+1)+1)))
  have co := ubp_prim (k := 8) (.cons 0 true) (2*(2*(2*(3*(3*(3*N+1)+1)+1))))
  have rd := u₁.seq (u₂.seq (u₃.seq (z₀.seq (pp.seq (c₂.seq t₂)))))
  have rb := f₁.seq (f₂.seq (f₃.seq (a₁.seq (a₂.seq (a₃.seq co)))))
  have z₁ := ubp_prim0 (k := 8) (.clear 0) rfl (2*(2*(2*M)) + P)
  have z₂ := ubp_prim0 (k := 8) (.clear 0) rfl M
  have inner := rd.seq (ubp_ifBlank (i := 4) rb z₁)
  have whole := c₁.seq (t₁.seq (ubp_ifBlank (i := 2) inner z₂))
  change UBP (guardP S n L) M _ _
  refine whole.mono ?_ (by simp only [max_def]; split_ifs <;> omega)
  -- the clock: every piece is at most quadratic in `Z`
  have q (a : ℕ) (ha : a ≤ Z) : (a+1)^2 ≤ (Z+1)^2 := sq_mono ha
  have e₁ := (unfrT_le M).trans (Nat.mul_le_mul_left 30 (q M (by omega)))
  have e₂ := (unfrT_le (2*M)).trans (Nat.mul_le_mul_left 30 (q (2*M) (by omega)))
  have e₃ := (unfrT_le (2*(2*M))).trans (Nat.mul_le_mul_left 30 (q (2*(2*M)) (by omega)))
  have g₁ := (frT_le N).trans (Nat.mul_le_mul_left 30 (q N (by omega)))
  have g₂ := (frT_le (3*N+1)).trans (Nat.mul_le_mul_left 30 (q (3*N+1) (by omega)))
  have g₃ := (frT_le (3*(3*N+1)+1)).trans (Nat.mul_le_mul_left 30 (q _ (by omega)))
  have h₁ := (catT_le (3*(3*(3*N+1)+1)+1)).trans (Nat.mul_le_mul_left 30 (q _ (by omega)))
  have h₂ := (catT_le (2*(3*(3*(3*N+1)+1)+1))).trans (Nat.mul_le_mul_left 30 (q _ (by omega)))
  have h₃ := (catT_le (2*(2*(3*(3*(3*N+1)+1)+1)))).trans (Nat.mul_le_mul_left 30 (q _ (by omega)))
  have Zsq : Z + 1 ≤ (Z+1)^2 := by nlinarith
  have tl₁ : (L+1) * (2*(M+1)+3) ≤ 5 * (Z+1)^2 := by
    have : (L+1) * (2*(M+1)+3) ≤ (Z+1) * (5*(Z+1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have tl₂ : (B+1) * (2*(2*(2*(2*M)) + P + 1)+3) ≤ 5 * (Z+1)^2 := by
    have : (B+1) * (2*(2*(2*(2*M)) + P + 1)+3) ≤ (Z+1) * (5*(Z+1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have tp : (prepP (k := 8) S n 7 4 5).pcount *
      (2*(2*(2*(2*M)) + (prepP (k := 8) S n 7 4 5).pcount) + 5) ≤ 5 * (Z+1)^2 := by
    change P * (2*(2*(2*(2*M)) + P) + 5) ≤ _
    have : P * (2*(2*(2*(2*M)) + P) + 5) ≤ (Z+1) * (5*(Z+1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  generalize (Z+1)^2 = Y at *
  simp only [max_def]
  split_ifs <;> omega

/-- The clock of the guard machine. -/
theorem guardMachine_time (S n L : ℕ) :
    (guardMachine S n L).time ≤ 600 * (2000 * (L + guardCount S n + predicateBound S n + 2) + 1)^2 := by
  have h := guardP_ubp S n L
  dsimp only at h
  generalize hZ : 2000 * (L + guardCount S n + predicateBound S n + 2) = Z at *
  have fit : ∀ i, inputBound (0 : Fin 8) (L+1) i ≤ L+1 := by
    intro i; simp only [inputBound, Function.update_apply]; split <;> omega
  obtain ⟨time, width⟩ := h _ fit
  have w0 := width 0
  rw [guardMachine, XProg.time_toMachineB]
  change (2 * (L + 1) + 2) + (guardP S n L).timeBoundT _ + (2 * (guardP S n L).lenBoundT _ 0 + 2) ≤ _
  have Zsq : Z + 1 ≤ (Z+1)^2 := by nlinarith
  have : L + 1 ≤ Z := by omega
  generalize (Z+1)^2 = Y at *
  omega

/-- The states of the guard machine. -/
theorem guardMachine_states (S n L : ℕ) :
    (guardMachine S n L).states ≤ 40000 + 37 * L + 36 * predicateBound S n + 60 * guardCount S n := by
  have sizeT (i : Fin 8) (l : ℕ) : (tailsP i l).size = 36*l+36 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change 36+(tailsP i l).size = _
      rw [ih]; omega
  have prep := size_le_pcount (prepP (k := 8) S n 7 4 5) (prepP_loopFree ..)
  rw [guardMachine, XProg.states_toMachineB, XProg.card_state]
  change (guardP S n L).size + _ + _ ≤ _
  simp only [guardP, readP, rebuildP, size, size_map, sizeT, Prim.pad]
  unfold guardCount at *
  simp only [unfrP, frP, catP, size, Prim.pad, unfrBody] at *
  omega

end Cost

end AdvancedEncryption.RingBTVW.TableFront
