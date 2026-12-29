import PE.ExpLUT.Impl.Arith.MatMul

/-!
# Gadget expansion of ring elements

Over `ℤ_{2^K − 1}`, multiplying a `K`-bit coefficient by `2^i` is the cyclic left rotation of its
bits by `i` (`cast_bitsVal_rot`). `rotB K N i A` rotates every `K`-bit block of the word `A`
(`N` blocks) by `i` bits, and `gexpE K N A` is the list of the `K` words `rotB K N i A`, `i < K`:
the words of `a, 2a, …, 2^{K−1} a` for the ring element `a` of `A`.

A program on 40 tapes computes it without lengthening any word (`noGrow_expand`), with a queue
`Q` (tape `16`) that receives the output bit by bit and a register `A` (tape `17`):

* `bitB`: `Q` takes the first bit of `A`; `A` drops it and takes its second bit (through tape
  `18`);
* `blockB`: one block, `K − 1` rounds of `bitB` (counter `23`, a copy of `1^(K−1)` on tape `12`),
  then `Q` takes the last bit and `A` the first bit kept on tape `19`: `Q` gains the block and
  `A` its rotation by one bit (`run_blockB`);
* `iterB`: the `N` blocks (counter `22`, a copy of `1^N` on tape `10`, `run_iterB`);
* `elemB`: load the next `N K` bits of the input (tape `4`, rotated) into `A` and run `iterB`
  `K` times (counter `21`, a copy of `1^K` on tape `11`, `run_elemB`);
* `expand`: `elemB` twice.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTScale

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTArith

/-! ### Words -/

theorem flatMap_blkW_take (L : ℕ) (A : List Bool) : ∀ n : ℕ,
    (List.range n).flatMap (fun c => blkW L c A) = A.take (n * L)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_blkW_take L A n, Nat.succ_mul, List.take_add]
    simp [blkW]

theorem flatMap_blkW {L n : ℕ} {A : List Bool} (h : A.length = n * L) :
    (List.range n).flatMap (fun c => blkW L c A) = A := by
  rw [flatMap_blkW_take, ← h, List.take_length]

theorem length_blkW_lt {K N t : ℕ} {A : List Bool} (hA : A.length = N * K) (ht : t < N) :
    (blkW K t A).length = K :=
  length_blkW (by rw [hA]; exact Nat.mul_le_mul_right K ht)

/-- Every block of `K` bits of `A` (`N` blocks) rotated left by `i` bits. -/
def rotB (K N i : ℕ) (A : List Bool) : List Bool :=
  (List.range N).flatMap fun t => rot i (blkW K t A)

/-- The words `rotB K N i A` for `i < K`, one after the other. -/
def gexpE (K N : ℕ) (A : List Bool) : List Bool := (List.range K).flatMap fun i => rotB K N i A

theorem length_rot_blkW {K N i t : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i ≤ K)
    (ht : t < N) : (rot i (blkW K t A)).length = K := by
  rw [length_rot _ _ (by rw [length_blkW_lt hA ht]; exact hi), length_blkW_lt hA ht]

theorem length_rotB {K N i : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i ≤ K) :
    (rotB K N i A).length = N * K :=
  flatMap_range_len fun _ ht => length_rot_blkW hA hi ht

theorem blkW_rotB {K N i t : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i ≤ K)
    (ht : t < N) : blkW K t (rotB K N i A) = rot i (blkW K t A) :=
  blkW_flatMap (fun _ hj => length_rot_blkW hA hi hj) ht

theorem rotB_zero {K N : ℕ} {A : List Bool} (hA : A.length = N * K) : rotB K N 0 A = A := by
  simp only [rotB, rot_zero]
  exact flatMap_blkW hA

theorem rotB_succ {K N i : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i + 1 ≤ K) :
    rotB K N 1 (rotB K N i A) = rotB K N (i + 1) A := by
  unfold rotB
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  rw [← rotB, blkW_rotB hA (by omega) ht', rot_rot (by rw [length_blkW_lt hA ht']; exact hi)]

theorem length_gexpE {K N : ℕ} {A : List Bool} (hA : A.length = N * K) :
    (gexpE K N A).length = K * (N * K) :=
  flatMap_range_len fun _ hi => length_rotB hA hi.le

theorem blkW_gexpE {K N i : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i < K) :
    blkW (N * K) i (gexpE K N A) = rotB K N i A :=
  blkW_flatMap (fun _ hj => length_rotB hA hj.le) hi

/-! ### Values -/

theorem bitsVal_append (a b : List Bool) :
    bitsVal (a ++ b) = bitsVal a * 2 ^ b.length + bitsVal b := by
  induction a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    simp only [List.cons_append, bitsVal, List.length_append, ih, pow_add]
    ring

/-- **Rotation is doubling** modulo `2^K − 1`. -/
theorem cast_bitsVal_rot {K i : ℕ} {l : List Bool} (hl : l.length = K) (hi : i ≤ K) :
    ((bitsVal (rot i l) : ℕ) : ZMod (2 ^ K - 1)) = (bitsVal l : ZMod (2 ^ K - 1)) * 2 ^ i := by
  have e1 : bitsVal l = bitsVal (l.take i) * 2 ^ (K - i) + bitsVal (l.drop i) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [bitsVal_append]; simp [hl]
  have e2 : bitsVal (rot i l) = bitsVal (l.drop i) * 2 ^ i + bitsVal (l.take i) := by
    rw [rot, bitsVal_append]; simp [hl, Nat.min_eq_left hi]
  have h2 : ((2 ^ K : ℕ) : ZMod (2 ^ K - 1)) = 1 := cast_two_pow_M K
  rw [e2, e1]
  push_cast
  have : (2 : ZMod (2 ^ K - 1)) ^ (K - i) * 2 ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi]; exact_mod_cast h2
  linear_combination (bitsVal (l.take i) : ZMod (2 ^ K - 1)) * this.symm

theorem cast_blk_rotB {K N i t : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i ≤ K)
    (ht : t < N) :
    ((blk K t (rotB K N i A) : ℕ) : ZMod (2 ^ K - 1)) =
      (blk K t A : ZMod (2 ^ K - 1)) * 2 ^ i := by
  have e : ∀ w : List Bool, blk K t w = bitsVal (blkW K t w) := fun _ => rfl
  rw [e, e, blkW_rotB hA hi ht, cast_bitsVal_rot (length_blkW_lt hA ht) hi]

/-! ### The program -/

/-- One bit: `Q` takes the first bit of `A`, `A` drops it and takes its second bit. -/
def bitB : Prog 40 :=
  seqs (push 16 17) [.prim (.copy 18 17), .prim (.tail 18), push 17 18, .prim (.clear 18)]

/-- One block of `K` bits: `Q` gains it and `A` its rotation by one bit. -/
def blockB : Prog 40 :=
  seqs (takeHead 19 17) [cloop 23 12 bitB, push 16 17, push 17 19, .prim (.clear 19)]

/-- The `N` blocks of `A`. -/
def iterB : Prog 40 := cloop 22 10 blockB

/-- Load `N K` bits of the input into `A`, then `K` rounds of `iterB`. -/
def elemB : Prog 40 := .seq (loadG 20 15 17 4) (cloop 21 11 iterB)

/-- Two ring elements. -/
def expand : Prog 40 := .seq elemB elemB

theorem noGrow_expand : expand.NoGrow := rfl

theorem wf_expand : expand.WF := wf_of_wfB rfl

theorem coinFree_expand : expand.CoinFree := coinFree_of_noGrow noGrow_expand

/-! ### Runs -/

/-- The bits of a block after its first: `Q` gains the first `n` bits of `A`, `A` drops them and
gains its bits `1 … n`. -/
theorem run_bits (s : Store 40) (h18 : s 18 = []) (h23 : s 23 = [])
    (hA : (s 12).length + 1 ≤ (s 17).length) (hQ : (s 12).length ≤ (s 16).length) :
    run (cloop 23 12 bitB) s = Function.update (Function.update s 16
      ((s 16).drop (s 12).length ++ (s 17).take (s 12).length)) 17
      ((s 17).drop (s 12).length ++ ((s 17).drop 1).take (s 12).length) := by
  let G : ℕ → Store 40 := fun j => Function.update (Function.update s 16
    ((s 16).drop j ++ (s 17).take j)) 17 ((s 17).drop j ++ ((s 17).drop 1).take j)
  refine run_cloop 23 12 bitB G s (by simp [G]) (by simp [G, h23]) fun j hj w => ?_
  have hj1 : j + 1 < (s 17).length := by omega
  have hjA : j < (s 17).length := by omega
  have hjQ : j < (s 16).length := by omega
  have hdA : hd ((s 17).drop j ++ ((s 17).drop 1).take j) = hd ((s 17).drop j) := hd_drop_append hjA
  have tl1 : ((s 16).drop j ++ (s 17).take j ++ [hd ((s 17).drop j)]).tail =
      (s 16).drop (j + 1) ++ (s 17).take (j + 1) := by
    rw [tail_drop_append hjQ, ← take_succ_hd hjA]
  have tl2 : ((s 17).drop j ++ ((s 17).drop 1).take j).tail =
      (s 17).drop (j + 1) ++ ((s 17).drop 1).take j := by
    have e : (s 17).drop j = (s 17)[j] :: (s 17).drop (j + 1) := List.drop_eq_getElem_cons hjA
    rw [e]; rfl
  have hd2 : hd ((s 17).drop (j + 1) ++ ((s 17).drop 1).take j) = hd ((s 17).drop (j + 1)) :=
    hd_drop_append hj1
  have tl3 : ((s 17).drop j ++ ((s 17).drop 1).take j ++ [hd ((s 17).drop (j + 1))]).tail =
      (s 17).drop (j + 1) ++ ((s 17).drop 1).take (j + 1) := by
    have e2 : ((s 17).drop 1).take (j + 1) =
        ((s 17).drop 1).take j ++ [hd (((s 17).drop 1).drop j)] :=
      take_succ_hd (by simp; omega)
    rw [tail_drop_append hjA, e2, List.drop_drop, Nat.add_comm 1 j]
  simp only [bitB, run_seqs_cons, run_seqs_nil, run_push, run_copy, run_tail, run_clear]
  funext t
  simp only [G, Function.update_apply]
  by_cases t23 : t = 23
  · subst t23; simp
  by_cases t18 : t = 18
  · subst t18; simp [h18]
  by_cases t17 : t = 17
  · subst t17; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    rw [tl2, hd2, tl3]
  by_cases t16 : t = 16
  · subst t16; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    rw [hdA, tl1]
  simp [t23, t18, t17, t16]

/-- **One block**: `Q` gains the first `K` bits of `A`; `A` drops them and gains their rotation by
one bit. -/
theorem run_blockB {K : ℕ} (hK : 0 < K) (s : Store 40) (h18 : s 18 = []) (h19 : s 19 = [])
    (h23 : s 23 = []) (h12 : (s 12).length + 1 = K) (hA : K ≤ (s 17).length)
    (hQ : K ≤ (s 16).length) :
    run blockB s = Function.update (Function.update s 16
      ((s 16).drop K ++ (s 17).take K)) 17 ((s 17).drop K ++ rot 1 ((s 17).take K)) := by
  set n := (s 12).length with hn
  have hb := run_bits (Function.update s 19 ((s 17).take 1)) (by simp [h18]) (by simp [h23])
    (by simp; omega) (by simp; omega)
  simp only [Function.update_of_ne (show (12 : Fin 40) ≠ 19 by decide),
    Function.update_of_ne (show (16 : Fin 40) ≠ 19 by decide),
    Function.update_of_ne (show (17 : Fin 40) ≠ 19 by decide)] at hb
  rw [← hn] at hb
  have hnA : n < (s 17).length := by omega
  have hnQ : n < (s 16).length := by omega
  have e1 : ((s 16).drop n ++ (s 17).take n ++
      [hd ((s 17).drop n ++ ((s 17).drop 1).take n)]).tail = (s 16).drop K ++ (s 17).take K := by
    rw [hd_drop_append hnA, tail_drop_append hnQ, ← take_succ_hd hnA, show n + 1 = K by omega]
  have hA0 : 0 < (s 17).length := by omega
  have e2 : ((s 17).drop n ++ ((s 17).drop 1).take n ++ [hd ((s 17).take 1)]).tail =
      (s 17).drop K ++ rot 1 ((s 17).take K) := by
    have e : (s 17).drop n = (s 17)[n] :: (s 17).drop (n + 1) := List.drop_eq_getElem_cons hnA
    have e3 : (s 17).take 1 = [hd (s 17)] := by
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos hA0
      rw [hl]; rfl
    have e4 : hd ((s 17).take 1) = hd (s 17) := by rw [e3]; rfl
    rw [e, e4, show n + 1 = K by omega]
    simp only [List.cons_append, List.tail_cons, rot, List.drop_take, List.take_take,
      Nat.min_eq_left (show 1 ≤ K by omega), e3, List.append_assoc, show K - 1 = n by omega]
  simp only [blockB, run_seqs_cons, run_seqs_nil, run_takeHead, hb, run_push, run_clear]
  funext t
  simp only [Function.update_apply]
  by_cases t19 : t = 19
  · subst t19; simp [h19]
  by_cases t17 : t = 17
  · subst t17; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    rw [e2]
  by_cases t16 : t = 16
  · subst t16; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    rw [e1]
  simp [t19, t17, t16]

/-- **The blocks of `A`**: `Q` gains `A`, and `A` becomes `rotB K N 1 A`. -/
theorem run_iterB {K N : ℕ} (hK : 0 < K) (s : Store 40) (h18 : s 18 = []) (h19 : s 19 = [])
    (h22 : s 22 = []) (h23 : s 23 = []) (h12 : (s 12).length + 1 = K) (h10 : (s 10).length = N)
    (hA : (s 17).length = N * K) (hQ : N * K ≤ (s 16).length) :
    run iterB s = Function.update (Function.update s 16
      ((s 16).drop (N * K) ++ s 17)) 17 (rotB K N 1 (s 17)) := by
  let R : ℕ → List Bool := fun j => (List.range j).flatMap fun t => rot 1 (blkW K t (s 17))
  let G : ℕ → Store 40 := fun j => Function.update (Function.update s 16
    ((s 16).drop (j * K) ++ (s 17).take (j * K))) 17 ((s 17).drop (j * K) ++ R j)
  have hfin := run_cloop 22 10 blockB G s (by simp [G, R]) (by simp [G, h22]) fun j hj w => by
    rw [h10] at hj
    have hjK : j * K + K ≤ N * K := by
      have := Nat.mul_le_mul_right K (show j + 1 ≤ N by omega); rwa [Nat.succ_mul] at this
    have e16 : (Function.update (G j) 22 w) 16 = (s 16).drop (j * K) ++ (s 17).take (j * K) := by
      simp [G]
    have e17 : (Function.update (G j) 22 w) 17 = (s 17).drop (j * K) ++ R j := by
      simp [G]
    have hb := run_blockB hK (Function.update (G j) 22 w) (by simp [G, h18]) (by simp [G, h19])
      (by simp [G, h23]) (by simpa [G] using h12) (by rw [e17]; simp; omega)
      (by rw [e16]; simp; omega)
    have t1 : ((s 17).drop (j * K) ++ R j).take K = blkW K j (s 17) := by
      rw [List.take_append_of_le_length (by simp; omega)]; rfl
    have t2 : ((s 17).drop (j * K) ++ R j).drop K = (s 17).drop ((j + 1) * K) ++ R j := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop, Nat.succ_mul]
    have t3 : ((s 16).drop (j * K) ++ (s 17).take (j * K)).drop K =
        (s 16).drop ((j + 1) * K) ++ (s 17).take (j * K) := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop, Nat.succ_mul]
    have t4 : (s 17).take ((j + 1) * K) = (s 17).take (j * K) ++ blkW K j (s 17) := by
      rw [Nat.succ_mul, List.take_add]; rfl
    have t5 : R (j + 1) = R j ++ rot 1 (blkW K j (s 17)) := by
      simp [R, List.range_succ, List.flatMap_append]
    rw [hb, e16, e17, t1, t2, t3]
    funext t
    simp only [G, Function.update_apply]
    by_cases t17 : t = 17
    · subst t17; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
      rw [t5, List.append_assoc]
    by_cases t16 : t = 16
    · subst t16; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
      rw [t4, List.append_assoc]
    by_cases t22 : t = 22
    · subst t22; simp
    simp [t17, t16, t22]
  rw [iterB, hfin, h10]
  have d : (s 17).drop (N * K) = [] := by rw [← hA, List.drop_length]
  have tk : (s 17).take (N * K) = s 17 := by rw [← hA, List.take_length]
  simp only [G, d, tk, List.nil_append]
  rfl

/-- **`K` rounds of the blocks**: `Q` gains `gexpE K N A`. -/
theorem run_kloop {K N : ℕ} (hK : 0 < K) (s : Store 40) (h18 : s 18 = []) (h19 : s 19 = [])
    (h21 : s 21 = []) (h22 : s 22 = []) (h23 : s 23 = []) (h12 : (s 12).length + 1 = K)
    (h10 : (s 10).length = N) (h11 : (s 11).length = K) (hA : (s 17).length = N * K)
    (hQ : K * (N * K) ≤ (s 16).length) :
    run (cloop 21 11 iterB) s = Function.update (Function.update s 16
      ((s 16).drop (K * (N * K)) ++ gexpE K N (s 17))) 17 (rotB K N K (s 17)) := by
  let F : ℕ → List Bool := fun i => (List.range i).flatMap fun i' => rotB K N i' (s 17)
  let G : ℕ → Store 40 := fun i => Function.update (Function.update s 16
    ((s 16).drop (i * (N * K)) ++ F i)) 17 (rotB K N i (s 17))
  have hlF : ∀ i ≤ K, (F i).length = i * (N * K) := fun i hi =>
    flatMap_range_len fun i' hi' => length_rotB hA (by omega)
  have hfin := run_cloop 21 11 iterB G s (by simp [G, F, rotB_zero hA]) (by simp [G, h21])
      fun i hi w => by
    rw [h11] at hi
    have hiK : i * (N * K) + N * K ≤ K * (N * K) := by
      have := Nat.mul_le_mul_right (N * K) (show i + 1 ≤ K by omega); rwa [Nat.succ_mul] at this
    have e16 : (Function.update (G i) 21 w) 16 = (s 16).drop (i * (N * K)) ++ F i := by simp [G]
    have e17 : (Function.update (G i) 21 w) 17 = rotB K N i (s 17) := by simp [G]
    have hb := run_iterB hK (Function.update (G i) 21 w) (by simp [G, h18]) (by simp [G, h19])
      (by simp [G, h22]) (by simp [G, h23]) (by simpa [G] using h12) (by simpa [G] using h10)
      (by rw [e17]; exact length_rotB hA (by omega))
      (by rw [e16]; simp [hlF i (by omega)]; omega)
    have t1 : ((s 16).drop (i * (N * K)) ++ F i).drop (N * K) =
        (s 16).drop ((i + 1) * (N * K)) ++ F i := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop, Nat.succ_mul]
    have t2 : F (i + 1) = F i ++ rotB K N i (s 17) := by
      simp [F, List.range_succ, List.flatMap_append]
    rw [hb, e16, e17, t1, rotB_succ hA (by omega)]
    funext t
    simp only [G, Function.update_apply]
    by_cases t17 : t = 17
    · subst t17; simp
    by_cases t16 : t = 16
    · subst t16; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
      rw [t2, List.append_assoc]
    by_cases t21 : t = 21
    · subst t21; simp
    simp [t17, t16, t21]
  rw [hfin, h11]
  rfl

/-- **One ring element**: load the next `N K` bits `A` of the input (rotating it) and append
`gexpE K N A` to `Q`. -/
theorem run_elemB {K N : ℕ} (hK : 0 < K) (s : Store 40) (h18 : s 18 = []) (h19 : s 19 = [])
    (h20 : s 20 = []) (h21 : s 21 = []) (h22 : s 22 = []) (h23 : s 23 = [])
    (h12 : (s 12).length + 1 = K) (h10 : (s 10).length = N) (h11 : (s 11).length = K)
    (h15 : (s 15).length = N * K) (hA : (s 17).length = N * K) (hX : N * K ≤ (s 4).length)
    (hQ : K * (N * K) ≤ (s 16).length) :
    run elemB s = Function.update (Function.update (Function.update s 4 (rot (N * K) (s 4))) 16
      ((s 16).drop (K * (N * K)) ++ gexpE K N ((s 4).take (N * K)))) 17
      (rotB K N K ((s 4).take (N * K))) := by
  have hl := run_loadG (C := 20) (W := 15) (S := 17) (x := 4) (by decide) (by decide) (by decide)
    s h20 (by omega) (by omega)
  rw [h15, ← hA, List.drop_length, List.nil_append, hA] at hl
  have hk := run_kloop hK (Function.update (Function.update s 17 ((s 4).take (N * K))) 4
    (rot (N * K) (s 4))) (by simp [h18]) (by simp [h19]) (by simp [h21]) (by simp [h22])
    (by simp [h23]) (by simpa using h12) (by simpa using h10) (by simpa using h11)
    (by simp; omega) (by simpa using hQ)
  rw [elemB, run_seq, hl, hk]
  funext t
  simp only [Function.update_apply]
  by_cases t17 : t = 17
  · subst t17; simp
  by_cases t16 : t = 16
  · subst t16; simp
  by_cases t4 : t = 4
  · subst t4; simp
  simp [t17, t16, t4]

/-- The output of `expand` on the input word `X` of two ring elements. -/
def zW (K N : ℕ) (X : List Bool) : List Bool :=
  gexpE K N (X.take (N * K)) ++ gexpE K N ((X.drop (N * K)).take (N * K))

/-- **Two ring elements**: `Q` (a word of `2 K N K` cells) becomes `zW K N X`; the input `X` is
restored. -/
theorem run_expand {K N : ℕ} (hK : 0 < K) (s : Store 40) (h18 : s 18 = []) (h19 : s 19 = [])
    (h20 : s 20 = []) (h21 : s 21 = []) (h22 : s 22 = []) (h23 : s 23 = [])
    (h12 : (s 12).length + 1 = K) (h10 : (s 10).length = N) (h11 : (s 11).length = K)
    (h15 : (s 15).length = N * K) (hA : (s 17).length = N * K)
    (hX : (s 4).length = 2 * (N * K)) (hQ : (s 16).length = 2 * (K * (N * K))) :
    run expand s = Function.update (Function.update s 16 (zW K N (s 4))) 17
      (rotB K N K (((s 4).drop (N * K)).take (N * K))) := by
  have h1 := run_elemB hK s h18 h19 h20 h21 h22 h23 h12 h10 h11 h15 hA (by omega) (by omega)
  have hlA : (rotB K N K ((s 4).take (N * K))).length = N * K :=
    length_rotB (by simp; omega) le_rfl
  have hlR : (rot (N * K) (s 4)).length = 2 * (N * K) := by rw [length_rot _ _ (by omega), hX]
  have hlG : (gexpE K N ((s 4).take (N * K))).length = K * (N * K) :=
    length_gexpE (by simp; omega)
  have h2 := run_elemB hK (Function.update (Function.update (Function.update s 4
    (rot (N * K) (s 4))) 16 ((s 16).drop (K * (N * K)) ++ gexpE K N ((s 4).take (N * K))))
    17 (rotB K N K ((s 4).take (N * K)))) (by simp [h18]) (by simp [h19]) (by simp [h20]) (by simp [h21])
    (by simp [h22]) (by simp [h23]) (by simpa using h12) (by simpa using h10)
    (by simpa using h11) (by simpa using h15) (by simpa using hlA) (by simp [hlR]; omega)
    (by simp [hlG])
  rw [expand, run_seq, h1, h2]
  have r2 : rot (N * K) (rot (N * K) (s 4)) = s 4 := by
    rw [rot_rot (by omega), show N * K + N * K = (s 4).length by omega, rot_length]
  have tk : (rot (N * K) (s 4)).take (N * K) = ((s 4).drop (N * K)).take (N * K) := by
    rw [take_rot (by omega)]
  have dq : ((s 16).drop (K * (N * K)) ++ gexpE K N ((s 4).take (N * K))).drop (K * (N * K)) =
      gexpE K N ((s 4).take (N * K)) := by
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop,
      show K * (N * K) + K * (N * K) = (s 16).length by omega, List.drop_length, List.nil_append]
  funext t
  simp only [Function.update_apply]
  by_cases t17 : t = 17
  · subst t17; simp [tk]
  by_cases t16 : t = 16
  · subst t16; simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
    rw [dq, tk]; rfl
  by_cases t4 : t = 4
  · subst t4; simp [r2]
  simp [t17, t16, t4]

/-! ### Steps -/

section Steps

variable {k : ℕ}

/-- A loop over a copy of `W` whose rounds cost at most `R` on every store that agrees with `s`
on the tapes `T`, which the body leaves alone. -/
theorem cnt_cloop_le (M : ℕ) (C W : Fin k) (body : Prog k) (T : List (Fin k))
    (hc : body.CoinFree) (hT : ∀ j ∈ T, body.Preserves j ∧ j ≠ C) (s : Store k) (R : ℕ)
    (hR : ∀ t : Store k, (∀ j ∈ T, t j = s j) → cnt M body t ≤ R) :
    cnt M (cloop C W body) s ≤ 2 * M + 5 + (s W).length * (2 * M + 4 + R) := by
  set s₀ := Function.update s C (s W)
  have hit : ∀ n, ∀ j ∈ T, ((roundStep C body)^[n] s₀) j = s j := by
    intro n
    induction n with
    | zero => intro j hj; simp [s₀, (hT j hj).2]
    | succ n ih =>
      intro j hj
      rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hc (hT j hj).1,
        Tape.tailAt, Function.update_of_ne (hT j hj).2, ih j hj]
  have e : cnt M (cloop C W body) s = 2 * M + 3 + cnt M (.loop C body) s₀ := by
    simp [cloop, cnt, Prim.pad, s₀]
  rw [e]
  simp only [cnt]
  have hs0 : (s₀ C).length = (s W).length := by simp [s₀]
  split_ifs
  · omega
  · have hsum : ∑ j ∈ Finset.range (s₀ C).length,
        ((2 * M + 3 + cnt M body (tailAt C ((roundStep C body)^[j] s₀))) + 1) ≤
        ∑ j ∈ Finset.range (s₀ C).length, (2 * M + 4 + R) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hR (tailAt C ((roundStep C body)^[j] s₀)) fun i hi => by
        rw [Tape.tailAt, Function.update_of_ne (hT i hi).2, hit j i hi]
      omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    rw [hs0] at hsum ⊢
    omega

end Steps

theorem cnt_push (M : ℕ) (i f : Fin 40) (t : Store 40) : cnt M (push i f) t = 2 * M + 4 := by
  simp only [push, sin, cnt, Prim.pad]
  split_ifs <;> ring

theorem cnt_bitB (M : ℕ) (t : Store 40) : cnt M bitB t = 10 * M + 17 := by
  simp only [bitB, seqs, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_blockB_le (M : ℕ) {K : ℕ} (t : Store 40) (h12 : (t 12).length + 1 = K) :
    cnt M blockB t ≤ (K + 1) * (12 * M + 22) := by
  have hb := cnt_cloop_le M 23 12 bitB [] rfl (fun _ h => absurd h (by simp))
    (run (takeHead 19 17) t) _
    fun u _ => le_of_eq (cnt_bitB M u)
  have e12 : (run (takeHead 19 17) t 12) = t 12 := by simp
  rw [e12] at hb
  have e : cnt M blockB t = 2 * (2 * M + 3) + cnt M (cloop 23 12 bitB) (run (takeHead 19 17) t) +
      2 * (2 * M + 4) + (2 * M + 3) := by
    simp only [blockB, seqs, cnt, cnt_push, takeHead, Prim.pad, run_seq]
    ring
  rw [e]
  have : (t 12).length * (2 * M + 4 + (10 * M + 17)) ≤ K * (12 * M + 22) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem cnt_iterB_le (M : ℕ) {K N : ℕ} (t : Store 40) (h12 : (t 12).length + 1 = K)
    (h10 : (t 10).length = N) :
    cnt M iterB t ≤ 2 * M + 5 + N * (2 * M + 4 + (K + 1) * (12 * M + 22)) := by
  have hp : blockB.Preserves 12 := preserves_of_preservesB rfl
  have := cnt_cloop_le M 22 10 blockB [12] rfl (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rw [hj]; exact And.intro hp (by decide)) t ((K + 1) * (12 * M + 22))
    fun u hu => cnt_blockB_le M (K := K) u (by rw [hu 12 (by simp)]; exact h12)
  rwa [h10] at this

theorem cnt_kloop_le (M : ℕ) {K N : ℕ} (t : Store 40) (h12 : (t 12).length + 1 = K)
    (h10 : (t 10).length = N) (h11 : (t 11).length = K) :
    cnt M (cloop 21 11 iterB) t ≤ 2 * M + 5 +
      K * (2 * M + 4 + (2 * M + 5 + N * (2 * M + 4 + (K + 1) * (12 * M + 22)))) := by
  have hp10 : iterB.Preserves 10 := preserves_of_preservesB rfl
  have hp12 : iterB.Preserves 12 := preserves_of_preservesB rfl
  have := cnt_cloop_le M 21 11 iterB [10, 12] rfl (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h
    · rw [h]; exact And.intro hp10 (by decide)
    · rw [h]; exact And.intro hp12 (by decide)) t
    (2 * M + 5 + N * (2 * M + 4 + (K + 1) * (12 * M + 22)))
    fun u hu => cnt_iterB_le M (K := K) (N := N) u (by rw [hu 12 (by simp)]; exact h12)
      (by rw [hu 10 (by simp)]; exact h10)
  rwa [h11] at this

/-- The rounds of the loops: at most `NK` loading rounds and `K N` blocks of `K` rounds. -/
def cE (M K N : ℕ) : ℕ :=
  2 * M + 5 + N * K * (2 * M + 4 + (4 * M + 8)) +
    (2 * M + 5 + K * (2 * M + 4 + (2 * M + 5 + N * (2 * M + 4 + (K + 1) * (12 * M + 22)))))

theorem cnt_elemB_le (M : ℕ) {K N : ℕ} (t : Store 40) (h12 : (t 12).length + 1 = K)
    (h10 : (t 10).length = N) (h11 : (t 11).length = K) (h15 : (t 15).length = N * K) :
    cnt M elemB t ≤ cE M K N := by
  have hl := cnt_cloop_le M 20 15 (loadStep 17 4) [] rfl (fun _ h => absurd h (by simp)) t _
    fun u _ => le_of_eq (cnt_loadStep M 17 4 u)
  have hp : ∀ j : Fin 40, (loadG 20 15 17 4).preservesB j = true →
      run (loadG 20 15 17 4) t j = t j := fun j hj =>
    run_eq_of_preserves _ (coinFree_of_noGrow (show (loadG 20 15 17 4).NoGrow from rfl))
      (preserves_of_preservesB hj) t
  have hk := cnt_kloop_le M (K := K) (N := N) (run (loadG 20 15 17 4) t) (by rw [hp 12 rfl]; exact h12)
    (by rw [hp 10 rfl]; exact h10) (by rw [hp 11 rfl]; exact h11)
  rw [h15] at hl
  have e : cnt M elemB t = cnt M (loadG 20 15 17 4) t +
      cnt M (cloop 21 11 iterB) (run (loadG 20 15 17 4) t) := rfl
  rw [e]
  unfold cE
  exact Nat.add_le_add hl hk

theorem cnt_expand_le (M : ℕ) {K N : ℕ} (t : Store 40) (h12 : (t 12).length + 1 = K)
    (h10 : (t 10).length = N) (h11 : (t 11).length = K) (h15 : (t 15).length = N * K) :
    cnt M expand t ≤ 2 * cE M K N := by
  have hp : ∀ j : Fin 40, elemB.preservesB j = true → run elemB t j = t j := fun j hj =>
    run_eq_of_preserves _ (coinFree_of_noGrow (show elemB.NoGrow from rfl))
      (preserves_of_preservesB hj) t
  have h1 := cnt_elemB_le M t h12 h10 h11 h15
  have h2 := cnt_elemB_le M (K := K) (N := N) (run elemB t) (by rw [hp 12 rfl]; exact h12)
    (by rw [hp 10 rfl]; exact h10) (by rw [hp 11 rfl]; exact h11) (by rw [hp 15 rfl]; exact h15)
  have e : cnt M expand t = cnt M elemB t + cnt M elemB (run elemB t) := rfl
  omega

theorem cE_le (M K N : ℕ) : cE M K N ≤ 60 * ((N + 1) * ((K + 1) * ((K + 1) * (M + 1)))) := by
  unfold cE
  nlinarith [Nat.zero_le (N * K * M), Nat.zero_le (K * N * K * M), Nat.zero_le (N * K * K),
    Nat.zero_le (K * K * M), Nat.zero_le (N * K * K * M)]

/-! ### Obliviousness -/

theorem obl_expand : expand.Obl := by
  simp only [expand, elemB, iterB, blockB, bitB, loadG, loadStep, cloop, seqs, push, sin,
    takeHead]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

end SigabaNeo.ComponentMachines.ExpLUTScale
