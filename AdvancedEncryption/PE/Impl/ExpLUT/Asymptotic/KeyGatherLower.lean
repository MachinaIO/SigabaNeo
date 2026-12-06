import PE.Impl.ExpLUT.Prog.KeyCorrection
import PE.Impl.ExpLUT.Asymptotic.Parameters
import SigabaNeoStd.Machines.Prog.LoopCostLower

/-! Pointwise clock lower bounds for the indexed reads used by the public key generator. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM AdvancedEncryption.ExpLUT.Prog

private theorem drop_clock (l : Fin 3 → ℕ) :
    (l 2)^2 ≤ Prog.timeBoundT ValVM.dropPc l := by
  let s := Function.update l 1 (l 2)
  have h := Prog.loop_entry_lower 1 (Prog.tl 0) s
  have hc : s 1 = l 2 := Function.update_self ..
  have scan : l 2 ≤ Prog.roundTimeT (Prog.timeBoundT (Prog.tl 0)) 1 s := by
    unfold Prog.roundTimeT
    have := le_supB s 1
    omega
  rw [hc] at h
  have lower := (Nat.mul_le_mul_left (l 2) scan).trans h
  rw [pow_two]
  exact lower.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

private theorem drop_register_clock (l : Fin 105 → ℕ) :
    (l (tR 2))^2 ≤ (compile (.drop 1 2)).timeBoundT l := by
  exact drop_clock (fun j => l (fDr 1 2 j))

/-- The unary offset is present after initialization, even when the source word is short. -/
theorem fetchRing_clock_lower {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (j : ℕ)
    (w : St) (oneBit : w rB1 = [false]) (l : Fin 105 → ℕ) (fit : Fits (enc N K w) l) :
    (j*(N*K))^2 ≤ (compile (fetchRingC N K j)).timeBoundT l := by
  let off := j*(N*K)
  let init := natC 2 rB1 off
  let s := (compile init).lenBoundT l
  let t := (compile (.cp 1 0)).lenBoundT s
  have output := (compile init).lenBoundT_spec l _ fit (enc N K (exec N K init w)) (by
    rw [law_compile hN hK]; simp <;> rfl)
  let u := exec N K init w
  have copied := (compile (.cp 1 0)).lenBoundT_spec s _ output (enc N K (exec N K (.cp 1 0) u)) (by
    rw [law_compile hN hK]; simp <;> rfl)
  have hbit : off ≤ t (tR 2) := by
    have h := copied (tR 2)
    simpa only [enc, encX_tR, exec_cp, u, init, exec_natC (N := N) (K := K) 2 rB1 (by decide) off w oneBit,
      Function.update_of_ne (by decide : (2 : Fin 64) ≠ 1), Function.update_self,
      List.length_replicate] using h
  have lower := (Nat.pow_le_pow_left hbit 2).trans (drop_register_clock t)
  exact lower.trans ((Nat.le_add_right ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..)))

/-- Successive reads accumulate their costs even when they use the same source register. -/
theorem gatherAppend_clock_lower {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (js : List ℕ)
    (w : St) (oneBit : w rB1 = [false]) (l : Fin 105 → ℕ) (fit : Fits (enc N K w) l) :
    (js.map (fun j => (j*(N*K))^2)).sum ≤ (compile (gatherAppendC N K js)).timeBoundT l := by
  induction js generalizing w l with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    let f := fetchRingC N K j
    let a : Code := .app 4 3
    let wf := exec N K f w
    let wa := exec N K a wf
    let lf := (compile f).lenBoundT l
    let la := (compile a).lenBoundT lf
    have hf := (compile f).lenBoundT_spec l _ fit (enc N K wf) (by
      rw [law_compile hN hK]; simp <;> rfl)
    have ha := (compile a).lenBoundT_spec lf _ hf (enc N K wa) (by
      rw [law_compile hN hK]; simp <;> rfl)
    have hbit : wa rB1 = [false] := by
      have hfbit := exec_writes (N := N) (K := K) f w rB1 (fetchRingC_preserves N K j rB1 (by decide) (by decide) (by decide))
      exact (exec_writes (N := N) (K := K) a wf rB1 (show a.writes rB1 = false from rfl)).trans (hfbit.trans oneBit)
    exact Nat.add_le_add (fetchRing_clock_lower hN hK j w oneBit l fit)
      ((ih wa hbit la ha).trans (Nat.le_add_left ..))

private def floor (N K : ℕ) (c : Code) (b : ℕ) : Prop :=
  ∀ w : St, w rB1 = [false] → ∀ l, Fits (enc N K w) l → b ≤ (compile c).timeBoundT l

private theorem front_floor {N K b} (p q : Code) (hp : floor N K p b) : floor N K (.seq p q) b :=
  fun w hb l hl => (hp w hb l hl).trans (Nat.le_add_right ..)

private theorem sum_floor {N K b d} (hN : 0 < N) (hK : 0 < K) (p q : Code)
    (keep : p.writes rB1 = false) (hp : floor N K p b) (hq : floor N K q d) :
    floor N K (.seq p q) (b+d) := by
  intro w hb l hl
  let v := exec N K p w
  have fit := (compile p).lenBoundT_spec l _ hl (enc N K v) (by rw [law_compile hN hK]; simp <;> rfl)
  have bit : v rB1 = [false] := (exec_writes p w rB1 keep).trans hb
  exact Nat.add_le_add (hp w hb l hl) (hq v bit _ fit)

private theorem skip_floor {N K b} (hN : 0 < N) (hK : 0 < K) (p q : Code)
    (keep : p.writes rB1 = false) (hq : floor N K q b) : floor N K (.seq p q) b := by
  simpa only [Nat.zero_add] using sum_floor hN hK p q keep (b := 0) (fun _ _ _ _ => Nat.zero_le _) hq

private theorem row_floor {N K} (hN : 0 < N) (hK : 0 < K) (src dst : Fin 64) (js : List ℕ) :
    floor N K (loadFamilyC N K src dst js) ((js.map (fun j => (j*(N*K))^2)).sum) := by
  apply skip_floor hN hK (.cp 0 src) _ rfl
  apply front_floor (gatherC N K js) (.cp dst 4)
  apply skip_floor hN hK (.clr 4) _ rfl
  exact gatherAppend_clock_lower hN hK js

private noncomputable def coordinateFloor (D : Dims) :
    PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W → ℕ
  | .inl (_, row) => ((Enum.list (α := Fin D.K)).map
      (fun c => (Enum.index (row,c)*(D.N*D.K))^2)).sum
  | .inr _ => 0

private theorem coordinate_floor (D : Dims) (hN : 0 < D.N) (hK : 0 < D.K) (q) :
    floor D.N D.K (correctionCoordC D q) (coordinateFloor D q) := by
  rcases q with ⟨i,r⟩ | q
  · apply front_floor (correctionLoadC D i r) _
    apply front_floor (loadFamilyC D.N D.K 16 rQa _) _
    simpa only [List.map_map,Function.comp_def,coordinateFloor] using row_floor hN hK 16 rQa
      ((Enum.list (α := Fin D.K)).map (fun c => Enum.index (r,c)))
  · exact fun _ _ _ _ => Nat.zero_le _

theorem correction_clock_lower (D : Dims) (hN : 0 < D.N) (hK : 0 < D.K) (w : St)
    (hb : w rB1 = [false]) (l : Fin 105 → ℕ) (hl : Fits (enc D.N D.K w) l) :
    (Enum.list.map (coordinateFloor D)).sum ≤ (compile (correctionC D)).timeBoundT l := by
  have rows (qs) : floor D.N D.K (correctionAppendC D qs) ((qs.map (coordinateFloor D)).sum) := by
    induction qs with
    | nil => exact fun _ _ _ _ => Nat.zero_le _
    | cons q qs ih =>
      apply sum_floor hN hK _ _ (correctionCoordC_frame D q _ (by simp)) (coordinate_floor D hN hK q)
      exact skip_floor hN hK (.app 18 rIa) _ rfl ih
  exact skip_floor hN hK (.clr 18) _ rfl (rows _) w hb l hl

private theorem sum_grid {α β} (xs : List α) (ys : List β) (f : α × β → ℕ) :
    ((xs.product ys).map f).sum = (xs.map (fun x => (ys.map (fun y => f (x,y))).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show (x::xs).product ys = ys.map (Prod.mk x) ++ xs.product ys from rfl]
    simp [List.map_map, Function.comp_def, ih]

private theorem index_range {α} [DecidableEq α] (xs : List α) (h : xs.Nodup) :
    xs.map xs.idxOf = List.range xs.length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact h.idxOf_getElem i (by simpa using hi)

private theorem sum_copies {α} (xs : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x, b ≤ f x) :
    xs.length * b ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add (h x) ih)

private theorem upper_half (s L R : ℕ) (h : 2*s ≤ L) :
    s*(s*R)^2 ≤ ((List.range L).map (fun j => (j*R)^2)).sum := by
  let f j := (j*R)^2
  have last := sum_copies (List.range (L-s)) (fun j => f (s+j)) (f s)
    (fun j => Nat.pow_le_pow_left (Nat.mul_le_mul_right R (Nat.le_add_right s j)) 2)
  rw [List.length_range] at last
  conv_rhs => rw [show L = s+(L-s) by omega, List.range_add, List.map_append, List.sum_append, List.map_map]
  exact ((Nat.mul_le_mul_right (f s) (show s ≤ L-s by omega)).trans last).trans (Nat.le_add_left ..)

private theorem one_grid (D : Dims) :
    (((Enum.list (α := Wb D × Fin D.K)).map (fun x => (Enum.index x*(D.N*D.K))^2)).sum) ≤
      (Enum.list.map (coordinateFloor D)).sum := by
  classical
  let row (r : Wb D) := ((Enum.list (α := Fin D.K)).map
    (fun c => (Enum.index (r,c)*(D.N*D.K))^2)).sum
  let total := ((Enum.list (α := Wb D)).map row).sum
  have grid : ((Enum.list (α := Wb D × Fin D.K)).map (fun x => (Enum.index x*(D.N*D.K))^2)).sum = total :=
    sum_grid _ _ _
  rw [grid]
  change _ ≤ (((Enum.list (α := Fin (setting D).E.W × Wb D)).map Sum.inl ++
    Enum.list.map Sum.inr).map (coordinateFloor D)).sum
  rw [List.map_append, List.sum_append]
  apply le_trans _ (Nat.le_add_right ..)
  rw [List.map_map]
  change total ≤ (((Enum.list (α := Fin (setting D).E.W)).product (Enum.list (α := Wb D))).map _).sum
  rw [sum_grid]
  let ws := Enum.list (α := Fin (setting D).E.W)
  have hw : 1 ≤ ws.length := by change 1 ≤ (List.finRange (2^D.b)).length; rw [List.length_finRange]; exact Nat.two_pow_pos _
  exact (Nat.le_mul_of_pos_left total hw).trans
    (sum_copies ws (fun _ => total) total (fun _ => le_rfl))

/-- All trapdoor coordinates are read, giving a degree-eighteen charge in the correction phase. -/
theorem correction_degree_lower (n : ℕ) (w : St) (hb : w rB1 = [false])
    (l : Fin 105 → ℕ) (hl : Fits (enc (dims n).N (dims n).K w) l) :
    (n+1)^18 ≤ (compile (correctionC (dims n))).timeBoundT l := by
  let D := dims n
  let u := n+1
  have hN : u^2 ≤ D.N := by have h := ring_degree_lower n; dsimp [D,u]; omega
  have hK : u ≤ D.K := by change n+1 ≤ 65536*(n+1); omega
  have hr : u^3 ≤ D.N*D.K := by simpa only [← pow_succ] using Nat.mul_le_mul hN hK
  let xs := Enum.list (α := Wb D × Fin D.K)
  have hlen : 2*(u^4) ≤ xs.length := by
    have hm : 2*u^3 ≤ D.mb := by change _ ≤ 3*(D.N*D.K)+408*u; omega
    have h := Nat.mul_le_mul hm hK
    simpa only [xs, Enum.length_prod, show (Enum.list (α := Wb D)).length = D.mb from List.length_finRange,
      show (Enum.list (α := Fin D.K)).length = D.K from List.length_finRange, pow_succ u 3, Nat.mul_assoc] using h
  have raw := upper_half (u^4) xs.length (D.N*D.K) hlen
  rw [← index_range xs Enum.nodup, List.map_map] at raw
  have mag : u^18 ≤ u^4*(u^4*(D.N*D.K))^2 := by
    calc u^18 = u^4*(u^4*u^3)^2 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) 2)
  exact ((mag.trans raw).trans (one_grid D)).trans (correction_clock_lower D
    (Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos n)) hN) ((Nat.succ_pos n).trans_le hK) w hb l hl)

end AdvancedEncryption.ExpLUT.Asymptotic
