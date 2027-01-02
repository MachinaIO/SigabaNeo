import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Ring
import SigabaNeoStd.Lattices.Algo.NegaG

/-!
# The ring multiply-accumulate

`rmac` adds the product of two ring elements of `ℤ_{2^K − 1}[X]/(X^N + 1)` to an accumulator:
`E := E + A · Bw`, all three words of `N` blocks of `K` bits (coefficient `0` first, blocks read
modulo `2^K − 1`, results not canonical). It runs `N` rounds; round `m` loads the coefficient
`b_m` of `Bw` into the register `R`, adds `b_m · A` to `E` block by block (`elemLoop` with the
scalar multiply-accumulate `macB`), and multiplies `E` by `X⁻¹` (`negRot`). After the rounds `E`
holds `−E₀ − A · Bw` (Horner's rule in `X⁻¹`, `neg_rhoG_eG`, with `X^{−N} = −1`), and a bitwise
complement negates it (`run_rmac`). Its time is `Θ(N² K M)` on words of length `M` (`cnt_rmac`).

The program runs on 40 tapes; the ring block uses the tapes `10`–`25`:
`10` `Cw`, `11` `W = 1^K`, `12` `P`, `13` `B`, `14` `D`, `15` `TOP`, `16` `LOW`, `18` `f`, `19` `Ce`,
`20` `U = 1^N`, `21` `Cn`, `22` `R`, `23` `E`, `24` `A`, `25` `Bw`.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open Cslib SigabaNeo.Lattices.Algo.NegaG

/-! ### Horner's rule with an accumulator -/

section Algebra

variable {Rg : Type} [CommRing Rg] {N : ℕ}

/-- The accumulator after `m` rounds `e := X⁻¹ (e + b_m a)`, from `c`. -/
def ffG (c a : Negacyclic Rg N) (b : ℕ → Rg) : ℕ → Negacyclic Rg N
  | 0 => c
  | m + 1 => rhoG (ffG c a b m + scG (b m) a)

theorem rhoG_add (x y : Negacyclic Rg N) : rhoG (x + y) = rhoG x + rhoG y := by
  rw [rhoG_eq_mul, rhoG_eq_mul, rhoG_eq_mul, mul_add]

theorem rhoG_zero : rhoG (0 : Negacyclic Rg N) = 0 := by rw [rhoG_eq_mul, mul_zero]

theorem ffG_eq (c a bb : Negacyclic Rg N) :
    ∀ m, ffG c a (coefG bb) m = rhoG^[m] c + rhoG (eG a bb m)
  | 0 => by simp [ffG, eG, rhoG_zero]
  | m + 1 => by
    rw [ffG, ffG_eq c a bb m, eG, Function.iterate_succ_apply']
    simp only [rhoG_add]
    abel

theorem coefG_rhoG_iter_N (hN : 0 < N) (c : Negacyclic Rg N) {i : ℕ} (hi : i < N) :
    coefG (rhoG^[N] c) i = -coefG c i := by
  have h1 := extG_rhoG_iter hN c N i
  have e1 : extG (rhoG^[N] c) i = coefG (rhoG^[N] c) i := by
    rw [extG, Nat.mod_eq_of_lt (by omega), mIfT hi]
  have e2 : extG c (i + N) = -coefG c i := by
    rw [extG, Nat.mod_eq_of_lt (by omega), mIfF (by omega), Nat.add_sub_cancel]
  rw [← e1, h1, e2]

/-- **After `N` rounds** the negated accumulator is `c + a · b`. -/
theorem neg_ffG (hN : 0 < N) (c a bb : Negacyclic Rg N) {i : ℕ} (hi : i < N) :
    -coefG (ffG c a (coefG bb) N) i = coefG (c + a * bb) i := by
  rw [ffG_eq, coefG_add, coefG_rhoG_iter_N hN c hi, coefG_add, ← neg_rhoG_eG a bb, coefG_neg]
  ring

end Algebra

/-! ### Words of ring elements -/

theorem cast_sub_two_pow {K v : ℕ} (hv : v ≤ 2 ^ K - 1) :
    ((2 ^ K - 1 - v : ℕ) : ZMod (2 ^ K - 1)) = -(v : ZMod (2 ^ K - 1)) := by
  rw [Nat.cast_sub hv, ZMod.natCast_self, zero_sub]

theorem blk_le {K e : ℕ} (l : List Bool) : blk K e l ≤ 2 ^ K - 1 := by
  have := blk_lt K e l; omega

/-- Block `i` of the elementwise result of a function of the blocks. -/
theorem blk_range_flatMap {K N : ℕ} {F : ℕ → ℕ} (hF : ∀ i, F i < 2 ^ K) {i : ℕ} (hi : i < N) :
    blk K i ((List.range N).flatMap fun j => Component.bitsBE K (F j)) = F i := by
  have h := Pointwise.blk_flatMap (K := K) (x := (List.range N).map F)
    (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv; exact hF j) (e := i) (by simpa)
  rw [List.flatMap_map] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

/-! ### The program -/

/-- One round: load `b_m`, add `b_m · A`, multiply by `X⁻¹`. -/
def rStep : Prog 40 :=
  seqs (loadG 10 11 22 25) [elemLoop 19 20 10 11 23 24 12 13 14 18 (macB 10 11 12 13 22 14 15 16),
    negRot 10 11 23]

/-- `E := E + A · Bw`. -/
def rmac : Prog 40 := .seq (cloop 21 20 rStep) (.prim (.carry notOp 23 23))

/-- The accumulator word after one round. -/
def rround (K N : ℕ) (A r v : List Bool) : List Bool :=
  let u := (List.range N).flatMap fun i => Component.bitsBE K (hornerV K (blk K i A) (blk K i v) r)
  u.drop K ++ (u.take K).map (!·)

/-- The accumulator words. -/
def rwords (K N : ℕ) (A Bw v : List Bool) : ℕ → List Bool
  | 0 => v
  | m + 1 => rround K N A ((Bw.drop (m * K)).take K) (rwords K N A Bw v m)

/-- The register `R` after `m` rounds. -/
def rreg (K : ℕ) (Bw r : List Bool) : ℕ → List Bool
  | 0 => r
  | m + 1 => (Bw.drop (m * K)).take K

theorem length_rround {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (A r v : List Bool) :
    (rround K N A r v).length = N * K := by
  have hu := length_flat_bitsBE K (fun i => hornerV K (blk K i A) (blk K i v) r) N
  have hKN : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  simp only [rround, List.length_append, List.length_drop, List.length_map, List.length_take, hu]
  omega

/-- The value of one round, block by block. -/
theorem blk_rround {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (A r v : List Bool) (hr : r.length = K)
    {i : ℕ} (hi : i < N) :
    ((blk K i (rround K N A r v) : ℕ) : ZMod (2 ^ K - 1)) =
      if i + 1 < N then (blk K (i + 1) v : ZMod (2 ^ K - 1)) +
          (blk K (i + 1) A : ZMod (2 ^ K - 1)) * (bitsVal r : ZMod (2 ^ K - 1))
      else -((blk K 0 v : ZMod (2 ^ K - 1)) +
          (blk K 0 A : ZMod (2 ^ K - 1)) * (bitsVal r : ZMod (2 ^ K - 1))) := by
  have hF : ∀ j, hornerV K (blk K j A) (blk K j v) r < 2 ^ K := fun j =>
    hornerV_lt (blk_lt _ _ _) r (blk_lt _ _ _)
  have hu := length_flat_bitsBE K (fun i => hornerV K (blk K i A) (blk K i v) r) N
  rw [rround, blk_negRot hu hi]
  split_ifs with h
  · rw [blk_range_flatMap hF h, cast_hornerV_K hr]
  · rw [cast_sub_two_pow (blk_le _), blk_range_flatMap hF hN, cast_hornerV_K hr]

/-- The ring element of a word of `N` blocks of `K` bits. -/
def decW (N K : ℕ) (w : List Bool) : Negacyclic (ZMod (2 ^ K - 1)) N :=
  Negacyclic.ofCoeffs fun i => ((blk K i.val w : ℕ) : ZMod (2 ^ K - 1))

theorem coefG_decW {N K : ℕ} (w : List Bool) {i : ℕ} (hi : i < N) :
    coefG (decW N K w) i = ((blk K i w : ℕ) : ZMod (2 ^ K - 1)) := by
  rw [decW, coefG_ofCoeffs _ hi]

theorem bitsVal_take_drop {K N m : ℕ} {Bw : List Bool} (hB : Bw.length = N * K) (hm : m < N) :
    bitsVal ((Bw.drop (m * K)).take K) = blk K m Bw := rfl

theorem length_take_drop {K N m : ℕ} {Bw : List Bool} (hB : Bw.length = N * K) (hm : m < N) :
    ((Bw.drop (m * K)).take K).length = K := by
  have := Nat.mul_le_mul_right K (show m + 1 ≤ N by omega)
  rw [Nat.succ_mul] at this
  simp only [List.length_take, List.length_drop, hB]; omega

/-- **The words of the rounds** hold the accumulators `ffG`. -/
theorem rwords_spec {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (A Bw v : List Bool)
    (hv : v.length = N * K) (hB : Bw.length = N * K) :
    ∀ m ≤ N, (rwords K N A Bw v m).length = N * K ∧ ∀ i < N,
      ((blk K i (rwords K N A Bw v m) : ℕ) : ZMod (2 ^ K - 1)) =
        coefG (ffG (decW N K v) (decW N K A) (coefG (decW N K Bw)) m) i
  | 0, _ => ⟨hv, fun i hi => by rw [rwords, ffG, coefG_decW _ hi]⟩
  | m + 1, hm => by
    obtain ⟨-, ih⟩ := rwords_spec hK hN A Bw v hv hB m (by omega)
    refine ⟨length_rround hK hN _ _ _, fun i hi => ?_⟩
    rw [rwords, blk_rround hK hN _ _ _ (length_take_drop hB (by omega)) hi, ffG,
      coefG_rhoG _ hi, bitsVal_take_drop hB (by omega)]
    split_ifs with h
    · rw [coefG_add, coefG_scG, ih _ h, coefG_decW _ h, coefG_decW _ (by omega : m < N)]
    · rw [coefG_add, coefG_scG, ih _ hN, coefG_decW _ hN, coefG_decW _ (by omega : m < N)]

/-- **The value of the ring multiply-accumulate**: the complement of the last word holds
`E + A · Bw`. -/
theorem rwords_final {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (A Bw v : List Bool)
    (hv : v.length = N * K) (hB : Bw.length = N * K) {i : ℕ} (hi : i < N) :
    ((blk K i ((rwords K N A Bw v N).map (!·)) : ℕ) : ZMod (2 ^ K - 1)) =
      coefG (decW N K v + decW N K A * decW N K Bw) i := by
  obtain ⟨hl, h⟩ := rwords_spec hK hN A Bw v hv hB N le_rfl
  have hle : (i + 1) * K ≤ (rwords K N A Bw v N).length := by
    rw [hl]; exact Nat.mul_le_mul_right K hi
  rw [Pointwise.blk_not hle, cast_sub_two_pow (blk_le _), h i hi, neg_ffG hN _ _ _ hi]

/-! ### The run -/

/-- The stores of the rounds. -/
def gR (K N : ℕ) (s : Store 40) (j : ℕ) : Store 40 :=
  Function.update (Function.update (Function.update s 23 (rwords K N (s 24) (s 25) (s 23) j)) 22
    (rreg K (s 25) (s 22) j)) 25 (rot (j * K) (s 25))

theorem length_rreg {K N : ℕ} {Bw r : List Bool} (hB : Bw.length = N * K) (hr : r.length = K) :
    ∀ m ≤ N, (rreg K Bw r m).length = K
  | 0, _ => hr
  | m + 1, hm => length_take_drop hB (by omega)

/-- The hypotheses of the ring block on a store. -/
structure RmacPre (K N : ℕ) (s : Store 40) : Prop where
  hK : 0 < K
  hN : 0 < N
  h10 : s 10 = []
  h18 : s 18 = []
  h19 : s 19 = []
  h21 : s 21 = []
  h11 : (s 11).length = K
  h20 : (s 20).length = N
  h22 : (s 22).length = K
  h12 : s 12 = wide K 0
  h13 : s 13 = wide K 0
  h14 : s 14 = wide K 0
  h15 : s 15 = topM K
  h16 : s 16 = lowM K
  h23 : (s 23).length = N * K
  h24 : (s 24).length = N * K
  h25 : (s 25).length = N * K

theorem run_rStep {K N : ℕ} {s : Store 40} (h : RmacPre K N s) {j : ℕ} (hj : j < N)
    (w : List Bool) :
    run rStep (Function.update (gR K N s j) 21 w) = Function.update (gR K N s (j + 1)) 21 w := by
  have hK := h.hK
  have hN := h.hN
  have hjK : j * K + K ≤ N * K := by
    have := Nat.mul_le_mul_right K (show j + 1 ≤ N by omega); rw [Nat.succ_mul] at this; exact this
  set t := Function.update (gR K N s j) 21 w with ht
  have tv : ∀ i : Fin 40, i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 25 → t i = s i := by
    intro i h1 h2 h3 h4; simp [t, gR, h1, h2, h3, h4]
  have t22 : t 22 = rreg K (s 25) (s 22) j := by simp [t, gR]
  have t23 : t 23 = rwords K N (s 24) (s 25) (s 23) j := by simp [t, gR]
  have t25 : t 25 = rot (j * K) (s 25) := by simp [t, gR]
  have hl22 : (t 22).length = K := by rw [t22]; exact length_rreg h.h25 h.h22 j hj.le
  have hl25 : (t 25).length = N * K := by rw [t25, length_rot _ _ (by rw [h.h25]; omega), h.h25]
  have hl11 : (t 11).length = K := by rw [tv 11 (by decide) (by decide) (by decide) (by decide), h.h11]
  -- load
  have hload := run_loadG (C := (10 : Fin 40)) (W := 11) (S := 22) (x := 25) (by decide) (by decide)
    (by decide) t (by rw [tv 10 (by decide) (by decide) (by decide) (by decide), h.h10])
    (by omega) (by omega)
  rw [hl11, List.drop_eq_nil_of_le (by rw [hl22]), List.nil_append, t25,
    take_rot (by rw [h.h25]; omega), rot_rot (by rw [h.h25]; omega)] at hload
  set t1 := Function.update (Function.update t 22 (((s 25).drop (j * K)).take K)) 25
    (rot (j * K + K) (s 25)) with ht1
  have t1v : ∀ i : Fin 40, i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 25 → t1 i = s i := by
    intro i h1 h2 h3 h4; simp [t1, h2, h4, tv i h1 h2 h3 h4]
  have t1_22 : t1 22 = ((s 25).drop (j * K)).take K := by simp [t1]
  have t1_23 : t1 23 = rwords K N (s 24) (s 25) (s 23) j := by simp [t1, t23]
  have hr : (t1 22).length = K := by rw [t1_22]; exact length_take_drop h.h25 hj
  -- element loop
  have hF : ∀ v b, v < 2 ^ K → b < 2 ^ K → hornerV K b v (t1 22) < 2 ^ K :=
    fun v b hv hb => hornerV_lt hb _ hv
  have hel := run_elemLoop (Ce := (19 : Fin 40)) (U := 20) (Cw := 10) (W := 11) (Q := 23) (S := 24)
    (P := 12) (B := 13) (D := 14) (f := 18) (op := macB 10 11 12 13 22 14 15 16) (by decide) hN
    (F := fun v b => hornerV K b v (t1 22)) (dv := fun _ _ => wide K 0) hF (fun _ _ => by simp)
    t1 ?_ (by rw [t1v 19 (by decide) (by decide) (by decide) (by decide), h.h19])
    (by rw [t1v 10 (by decide) (by decide) (by decide) (by decide), h.h10])
    (by rw [t1v 18 (by decide) (by decide) (by decide) (by decide), h.h18])
    (by rw [t1v 11 (by decide) (by decide) (by decide) (by decide), h.h11])
    (by rw [t1v 20 (by decide) (by decide) (by decide) (by decide), h.h20])
    (by rw [t1_23]; exact (rwords_spec hK hN _ _ _ h.h23 h.h25 j hj.le).1)
    (by rw [t1v 24 (by decide) (by decide) (by decide) (by decide), h.h24])
    (by rw [t1v 12 (by decide) (by decide) (by decide) (by decide), h.h12])
    (by rw [t1v 13 (by decide) (by decide) (by decide) (by decide), h.h13])
    (by rw [t1v 14 (by decide) (by decide) (by decide) (by decide), h.h14])
  swap
  · intro t' v b hv hb hfr hP hB
    have f : ∀ i : Fin 40, i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 24 → i ≠ 12 → i ≠ 13 →
        i ≠ 19 → t' i = s i := fun i a1 a2 a3 a4 a5 a6 a7 a8 =>
      (hfr i a3 a5 a6 a7 a8).trans (t1v i a1 a2 a3 a4)
    have hD : t' 14 = wide K 0 := (f 14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans h.h14
    have h22' : t' 22 = t1 22 := hfr 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [run_macB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hv hb t'
      ((f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h.h10)
      (by rw [f 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h.h11])
      (by rw [h22', hr]) hP hB hD
      ((f 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h.h15)
      ((f 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans h.h16), h22']
    rw [← hD, Function.update_eq_self]
  -- negation rotation
  simp only [rStep, run_seqs_cons, run_seqs_nil]
  rw [hload, hel]
  have hu := length_flat_bitsBE K (fun i =>
    hornerV K (blk K i (t1 24)) (blk K i (t1 23)) (t1 22)) N
  rw [run_negRot (C := (10 : Fin 40)) (W := 11) (e := 23) (by decide) _
    (by simp [t1v 10 (by decide) (by decide) (by decide) (by decide), h.h10])
    (by simp [t1v 11 (by decide) (by decide) (by decide) (by decide), h.h11, hu]; omega)]
  have e11 : (Function.update t1 23 ((List.range N).flatMap fun i =>
      Component.bitsBE K (hornerV K (blk K i (t1 24)) (blk K i (t1 23)) (t1 22)))) 11 = s 11 := by
    simp [t1v 11 (by decide) (by decide) (by decide) (by decide)]
  rw [e11, h.h11]
  have key : (((List.range N).flatMap fun i =>
      Component.bitsBE K (hornerV K (blk K i (t1 24)) (blk K i (t1 23)) (t1 22))).drop K ++
      (((List.range N).flatMap fun i =>
        Component.bitsBE K (hornerV K (blk K i (t1 24)) (blk K i (t1 23)) (t1 22))).take K).map (!·)) =
      rwords K N (s 24) (s 25) (s 23) (j + 1) := by
    rw [rwords, t1v 24 (by decide) (by decide) (by decide) (by decide), t1_23, t1_22]; rfl
  simp only [Function.update_self, key]
  funext i
  simp only [gR, t1, t, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; contradiction) | simp_all [Nat.succ_mul, rreg]

/-- **The run of the ring multiply-accumulate.** -/
theorem run_rmac {K N : ℕ} {s : Store 40} (h : RmacPre K N s) :
    run rmac s = Function.update (Function.update s 23
      ((rwords K N (s 24) (s 25) (s 23) N).map (!·))) 22 (rreg K (s 25) (s 22) N) := by
  have hl := run_cloop 21 20 rStep (gR K N s) s
    (by simp [gR, rwords, rreg, rot_zero]) (by simp [gR, h.h21])
    (fun j hj w => run_rStep h (by rwa [h.h20] at hj) w)
  simp only [rmac, run_seq, hl, h.h20, run_prim, Prim.apply, gR]
  rw [show N * K = (s 25).length from h.h25.symm, rot_length]
  funext i
  simp only [gR, Function.update_apply, carryOp_notOp]
  split_ifs <;> first | rfl | (subst_vars; contradiction) | simp_all

/-! ### Running time -/

theorem noGrow_rmac : rmac.NoGrow := rfl
theorem coinFree_rmac : rmac.CoinFree := rfl
theorem preserves_rStep_11 : rStep.Preserves 11 := preserves_of_preservesB rfl
theorem preserves_rStep_20 : rStep.Preserves 20 := preserves_of_preservesB rfl
theorem coinFree_rStep : rStep.CoinFree := rfl

theorem obl_rmac : rmac.Obl := by
  simp only [rmac, rStep, seqs, elemLoop, elemBody, cloop, swapG, loadG, swapStep, loadStep, push,
    sin, takeHead, setZero, macB, macStep, dblB, cmaddB, maddRest, negRot, npush, add]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

/-- The steps of one round. -/
def cRound (M K N : ℕ) : ℕ :=
  (2 * M + 4 + K * (6 * M + 12)) + cElem M K N (2 * M + 4 + K * (30 * M + 50)) +
    (2 * M + 4 + K * (2 * M + 4 + (2 * M + 4)))

/-- The steps of the ring multiply-accumulate, with every sweep charged `M`. -/
def cRmac (M K N : ℕ) : ℕ := 2 * M + 4 + N * (2 * M + 4 + cRound M K N) + (2 * M + 3)

theorem cnt_rStep (M : ℕ) {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (t : Store 40)
    (h11 : (t 11).length = K) (h20 : (t 20).length = N) : cnt M rStep t = cRound M K N := by
  have pl : (loadG 10 11 22 25 : Prog 40).Preserves 11 := preserves_of_preservesB rfl
  have pl' : (loadG 10 11 22 25 : Prog 40).Preserves 20 := preserves_of_preservesB rfl
  have pe : (elemLoop 19 20 10 11 23 24 12 13 14 18 (macB 10 11 12 13 22 14 15 16) : Prog 40).Preserves
    11 := preserves_of_preservesB rfl
  have pm : (macB 10 11 12 13 22 14 15 16 : Prog 40).Preserves 11 := preserves_of_preservesB rfl
  have cm : (macB 10 11 12 13 22 14 15 16 : Prog 40).CoinFree := rfl
  set t1 := run (loadG 10 11 22 25) t
  have e1 : t1 11 = t 11 := run_eq_of_preserves (loadG 10 11 22 25 : Prog 40) rfl pl t
  have e2 : t1 20 = t 20 := run_eq_of_preserves (loadG 10 11 22 25 : Prog 40) rfl pl' t
  have e3 : run (elemLoop 19 20 10 11 23 24 12 13 14 18 (macB 10 11 12 13 22 14 15 16)) t1 11 =
      t 11 := (run_eq_of_preserves (elemLoop 19 20 10 11 23 24 12 13 14 18
        (macB 10 11 12 13 22 14 15 16) : Prog 40) rfl pe t1).trans e1
  simp only [rStep, seqs, cnt]
  rw [cnt_loadG M _ _ _ _ t (by omega), h11,
    cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) pm cm t1 (by rw [e1, h11]) hK
      (by rw [e2, h20]) hN (fun t'' ht'' => by
        rw [cnt_macB M t'' (by rw [ht'', e1, h11]; exact hK), ht'', e1, h11]),
    cnt_negRot M _ _ _ _ (by rw [e3, h11]; exact hK), e3, h11, cRound]
  ring

/-- **The steps of the ring multiply-accumulate.** -/
theorem cnt_rmac (M : ℕ) {K N : ℕ} (hK : 0 < K) (hN : 0 < N) {s : Store 40}
    (h11 : (s 11).length = K) (h20 : (s 20).length = N) :
    cnt M rmac s = cRmac M K N := by
  have hQ : ∀ t : Store 40, ((t 11).length = K ∧ (t 20).length = N) →
      ((roundStep 21 rStep t) 11).length = K ∧ ((roundStep 21 rStep t) 20).length = N := by
    intro t ht
    simp only [roundStep]
    rw [run_eq_of_preserves _ coinFree_rStep preserves_rStep_11,
      run_eq_of_preserves _ coinFree_rStep preserves_rStep_20]
    simpa [Tape.tailAt, Function.update_apply] using ht
  have hc := cnt_cloop_pos M 21 20 rStep (fun t => (t 11).length = K ∧ (t 20).length = N)
    (cRound M K N) hQ (fun t ht => cnt_rStep M hK hN _
      (by simpa [Tape.tailAt, Function.update_apply] using ht.1)
      (by simpa [Tape.tailAt, Function.update_apply] using ht.2)) s
    (by simp [Function.update_apply, h11, h20]) (by rw [h20]; exact hN)
  simp only [rmac, cnt, Prim.pad]
  rw [hc, h20, cRmac]
  ring

end SigabaNeo.ComponentMachines.RingArithmetic
