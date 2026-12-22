import PE.RingBTVW.TableFront
import SigabaNeoStd.Machines.Prog.FramedKit
import SigabaNeoStd.Machines.Prog.FrameMatch
import SigabaNeoStd.Machines.Prog.Lookup
import SigabaNeoStd.Machines.Prog.GuardLength
import SigabaNeoStd.Machines.Prog.StraightSize
import SigabaNeoStd.Machines.Prog.FamilyCost

/-!
# The KeyGen guard on table words

`guardP S n L` checks the length of a KeyGen request, validates the table word
and replaces it by its predicate encoding. `checked_run` proves that the sampler
starts with the rewritten request exactly when both checks succeed. Rejection
returns the empty key even for a malformed master secret.
-/

namespace AdvancedEncryption.RingBTVW.TableFront

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog LayerProgram Turing

/-- Frame the three fields and concatenate them on tape `0`. -/
def rebuildP : Prog 8 :=
  .seq (map ![3,4,5] frP) <| .seq (map ![6,4,5] frP) <| .seq (map ![7,4,5] frP) <|
  .seq (map ![0,3,4] catP) <| .seq (map ![0,6,4] catP) <| (map ![0,7,4] catP)

/-- Read the three fields into tapes `3`, `6`, `7`, rewrite the last one and measure it on `4`. -/
def readP (S n : ℕ) : Prog 8 :=
  .seq (map ![0,3,4,5] unfrP) <| .seq (map ![0,6,4,5] unfrP) <| .seq (map ![0,7,4,5] unfrP) <|
  .seq (.prim (.clear 0)) <| .seq (prepP S n 7 4 5) <| .seq (.prim (.copy 4 7))
    (tailsP 4 (predicateBound S n))

/-- The guard program: the request length, then the rewritten predicate length. -/
def guardP (S n L : ℕ) : Prog 8 :=
  .seq (.prim (.copy 2 0)) <| .seq (tailsP 2 L) <|
    .ifBlank 2 (.seq (readP S n) (.ifBlank 4 rebuildP (.prim (.clear 0)))) (.prim (.clear 0))

/-! ### Certificates -/

theorem rebuildP_wf : rebuildP.WF :=
  ⟨WF.map (by decide) wf_frP, WF.map (by decide) wf_frP, WF.map (by decide) wf_frP,
    WF.map (by decide) wf_catP, WF.map (by decide) wf_catP, WF.map (by decide) wf_catP⟩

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
  fin_cases i <;> simp

private theorem run_map_catP {k : ℕ} {u : Fin 3 → Fin k} (hu : Function.Injective u)
    (s : Store k) :
    (map u catP).run s = Function.update (Function.update (Function.update s (u 0)
      (s (u 0) ++ s (u 1))) (u 1) []) (u 2) [] := by
  rw [run_map hu, run_catP (s ∘ u), extend_update hu, extend_update hu, extend_update hu,
    extend_comp_self]
  rfl

private theorem rebuildP_run (h k w : List Bool) :
    rebuildP.run ![[], [], [], h, [], [], k, w] =
      inputStore 0 (SigabaNeo.encodeTuple [h, k, w]) := by
  simp only [rebuildP, run_seq]
  rw [FramedKit.run_map_frP (u := ![3,4,5]) (by decide) _ (by simp)]
  rw [FramedKit.run_map_frP (u := ![6,4,5]) (by decide) _ (by simp)]
  rw [FramedKit.run_map_frP (u := ![7,4,5]) (by decide) _ (by simp)]
  rw [run_map_catP (by decide), run_map_catP (by decide), run_map_catP (by decide)]
  funext i
  fin_cases i <;> simp [inputStore, encodeTuple_cons, encodeTuple_nil]

/-- On acceptance all scratch tapes are blank and tape zero holds the rewritten request.
On rejection the input tape is empty. -/
theorem guardP_run (L : ℕ) (h k w : List Bool) :
    let x := SigabaNeo.encodeTuple [h, k, w]
    let t := (guardP S n L).run (inputStore 0 x)
    if x.length ≤ L ∧ (prep S n w).length ≤ predicateBound S n then
      t = inputStore 0 (SigabaNeo.encodeTuple [h, k, prep S n w])
    else t 0 = [] := by
  dsimp only
  have shape : SigabaNeo.encodeTuple [h, k, w] =
      MultiTapeTM.frame h ++ (MultiTapeTM.frame k ++ MultiTapeTM.frame w) := by
    simp [encodeTuple_cons, encodeTuple_nil]
  generalize hx : SigabaNeo.encodeTuple [h, k, w] = x
  rw [hx] at shape
  simp only [guardP, run_seq, run_copy, run_tailsP, run_ifBlank, Function.update_self,
    show ∀ y, inputStore (0 : Fin 8) y 0 = y from fun y => by simp [inputStore]]
  by_cases len : x.length ≤ L
  · have drop : x.drop L = [] := List.drop_eq_nil_of_le len
    rw [ite_eq_left drop]
    have start : Function.update (Function.update (inputStore (0 : Fin 8) x) 2 x) 2 (x.drop L) =
        ![MultiTapeTM.frame h ++ (MultiTapeTM.frame k ++ MultiTapeTM.frame w),
          [], [], [], [], [], [], []] := by
      rw [drop, shape]
      funext i
      fin_cases i <;> simp [inputStore]
    rw [start, readP_run]
    by_cases fits : (prep S n w).length ≤ predicateBound S n
    · have blank : (prep S n w).drop (predicateBound S n) = [] := List.drop_eq_nil_of_le fits
      have four : (![[], [], [], h, (prep S n w).drop (predicateBound S n), [], k, prep S n w] :
          Store 8) = ![[], [], [], h, [], [], k, prep S n w] := by rw [blank]
      rw [four, ite_eq_left (And.intro len fits)]
      simp only [Matrix.cons_val, ite_true]
      rw [rebuildP_run]
    · have long : (prep S n w).drop (predicateBound S n) ≠ [] := by
        intro e; exact fits (List.drop_eq_nil_iff.mp e)
      simp [long, fits]
  · have long : x.drop L ≠ [] := mt List.drop_eq_nil_iff.mp len
    simp [long, len]

end Run

/-! ### Dispatch in the sampler's work tapes -/

/-- The sampler reads from tape 255. Its other tapes are available as scratch space
until the guard accepts, at which point the guard has cleared them. -/
def ports : Fin 8 ↪ Fin 257 :=
  ⟨![255, 1, 2, 3, 4, 5, 6, 7], by decide⟩

def front (S n L : ℕ) : XProg 257 :=
  .frame ports (.prog (guardP S n L))

def checked (S n L : ℕ) (p : XProg 257) (o : Fin 257) : XProg 257 :=
  .seq (front S n L) (.ifBlank 255 (.prog (.prim (.clear o))) p)

private theorem start_store (x : List Bool) :
    (fun j => inputStore (255 : Fin 257) x (ports j)) = inputStore 0 x := by
  funext j
  change inputStore (ports 0) x (ports j) = _
  simp [inputStore, Function.update_apply]

private theorem replace_store (x y : List Bool) :
    embedF ports (inputStore 255 x) (inputStore 0 y) = inputStore 255 y := by
  funext j
  rcases embedF_cases ports (inputStore 255 x) (inputStore 0 y) j with ⟨no, eq⟩ | ⟨a,rfl,eq⟩
  · have h : j ≠ ports 0 := by
      rintro rfl
      rw [partialInv_self] at no
      contradiction
    rw [eq]
    change inputStore (ports 0) x j = inputStore (ports 0) y j
    simp [inputStore, h]
  · rw [eq]
    exact (congrFun (start_store y) a).symm

private theorem checked_law (S n L : ℕ) (p : XProg 257) (o : Fin 257) (h k w : List Bool) :
    let x := SigabaNeo.encodeTuple [h, k, w]
    ((checked S n L p o).law (inputStore 255 x)).map (fun s => s o) =
      if x.length ≤ L ∧ (prep S n w).length ≤ predicateBound S n then
        (p.law (inputStore 255 (SigabaNeo.encodeTuple [h, k, prep S n w]))).map (fun s => s o)
      else PMF.pure [] := by
  intro x
  have branch (a b : XProg 257) (s : Store 257) :
      (XProg.ifBlank 255 a b).law s = if s 255 = [] then a.law s else b.law s := by
    unfold XProg.law; rw [XProg.denote]; split <;> rfl
  rw [checked, XProg.law_seq, front, XProg.law_frame, start_store, XProg.law_prog,
    law_eq_run_of_coinFree _ (guardP_coinFree ..), PMF.pure_map, PMF.pure_bind, branch]
  have res := guardP_run S n L h k w
  dsimp only at res
  by_cases ok : x.length ≤ L ∧ (prep S n w).length ≤ predicateBound S n
  · rw [ite_eq_left ok] at res
    rw [ite_eq_left ok, res, replace_store, ite_eq_right]
    simp only [inputStore, Function.update_self]
    intro empty
    have len := congrArg List.length empty
    simp [encodeTuple_cons, encodeTuple_nil] at len
  · rw [ite_eq_right ok] at res
    rw [ite_eq_right ok, ite_eq_left]
    · simp [XProg.law_prim, Prim.apply]
    · change embedF ports _ _ (ports 0) = []
      rw [embedF_apply_self, res]

/-- The unbounded loader can time out on an overlong request. Such a request is
rejected even by the complete program, so an earlier cutoff also emits nothing. -/
theorem checked_run (S n L : ℕ) (p : XProg 257) (hp : p.WF) (o : Fin 257) (h k w : List Bool) :
    let x := SigabaNeo.encodeTuple [h, k, w]
    ((checked S n L p o).toMachineT 255 o L).run x =
      if x.length ≤ L ∧ (prep S n w).length ≤ predicateBound S n then
        (p.law (inputStore 255 (SigabaNeo.encodeTuple [h, k, prep S n w]))).map (fun s => s o)
      else PMF.pure [] := by
  intro x
  have wf : (checked S n L p o).WF := ⟨guardP_wf .., trivial, hp⟩
  rw [XProg.run_reject _ wf _ _ _ x, checked_law]
  intro long
  rw [checked_law, ite_eq_right (fun h => (Nat.not_le_of_lt long) h.1)]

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
  have rd := u₁.seq (u₂.seq (u₃.seq (z₀.seq (pp.seq (c₂.seq t₂)))))
  have rb := f₁.seq (f₂.seq (f₃.seq (a₁.seq (a₂.seq a₃))))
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

/-- The guard shares the sampler's loader and work tapes. -/
theorem guardP_size (S n L : ℕ) :
    (guardP S n L).size ≤ 40000 + 37 * L + 36 * predicateBound S n + 60 * guardCount S n := by
  have sizeT (i : Fin 8) (l : ℕ) : (tailsP i l).size = 36*l+36 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change 36+(tailsP i l).size = _
      rw [ih]; omega
  have prep := size_le_pcount (prepP (k := 8) S n 7 4 5) (prepP_loopFree ..)
  simp only [guardP, readP, rebuildP, size, size_map, sizeT, Prim.pad]
  unfold guardCount at *
  simp only [unfrP, frP, catP, size, Prim.pad, unfrBody] at *
  omega

/-- The static bound supplied to the sampler after the table check. -/
def guardBound (S n L : ℕ) : ℕ :=
  2000 * (L + guardCount S n + predicateBound S n + 2)

def samplerInput (S n L : ℕ) : Fin 257 → ℕ :=
  (front S n L).lenBoundT (inputBound 255 L)

/-- The guard is quadratic in its workspace bound. The sampler runs at the actual
per-tape bounds computed by the compiler, including the scratch tapes. -/
theorem checked_time (S n L : ℕ) (p : XProg 257) (o : Fin 257) :
    let Z := guardBound S n L
    let v := samplerInput S n L
    (∀ i, v i ≤ Z) ∧
      ((checked S n L p o).toMachineT 255 o L).time ≤
        (2*Z+2) + p.timeBoundT v + (2*p.lenBoundT v o+2) + 510*(Z+1)^2 := by
  intro Z v
  let a := inputBound (255 : Fin 257) L
  have fit (i : Fin 257) : a i ≤ L := by
    simp [a, inputBound, Function.update_apply]
    split <;> omega
  have big : L ≤ Z := by unfold Z guardBound; omega
  obtain ⟨gt, gw⟩ := guardP_ubp S n L (fun j => a (ports j))
    (fun j => (fit _).trans (Nat.le_succ _))
  have hv (i : Fin 257) : v i ≤ Z := by
    change embedF ports a ((guardP S n L).lenBoundT (fun j => a (ports j))) i ≤ Z
    rcases embedF_cases ports a ((guardP S n L).lenBoundT (fun j => a (ports j))) i with
      ⟨_, eq⟩ | ⟨j, _, eq⟩
    · rw [eq]; exact (fit i).trans big
    · rw [eq]; exact gw j
  refine ⟨hv, ?_⟩
  let reject := Prog.prim (.clear o)
  have hr : reject.timeBoundT v ≤ 2*(Z+1)+3 := ((ubp_prim0 (.clear o) rfl Z) v hv).1
  have ht : (front S n L).timeBoundT a ≤ 500*(Z+1)^2 := gt
  have ho : (checked S n L p o).lenBoundT a o = p.lenBoundT v o := by
    change max (Function.update v o 0 o) (p.lenBoundT v o) = _
    rw [Function.update_self, Nat.zero_max]
  change (2*L+2) + ((front S n L).timeBoundT a + (max (reject.timeBoundT v)
    (p.timeBoundT v) + 1)) + (2*(checked S n L p o).lenBoundT a o + 2) ≤ _
  rw [ho]
  have : 2*(Z+1)+4 ≤ 10*(Z+1)^2 := by nlinarith
  omega

theorem checked_states (S n L : ℕ) (p : XProg 257) (o : Fin 257) :
    ((checked S n L p o).toMachineT 255 o L).states =
      (p.toMachineT 255 o L).states + (guardP S n L).size + 37 := by
  rw [XProg.states_toMachineT, XProg.states_toMachineT, XProg.card_state, XProg.card_state]
  change (guardP S n L).size + (36 + p.size + 1) + 4 = _
  omega

end Cost

end AdvancedEncryption.RingBTVW.TableFront
