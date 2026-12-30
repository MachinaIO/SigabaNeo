import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Uniform
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

private theorem uni_ok : KernelOk rnsUniformSample_prog.decoded rnsUniformSample_kernel.body
    "bgv_rns_uniform_sample_param_0" "bgv_rns_uniform_sample_param_1" "bgv_rns_uniform_sample_param_2" "bgv_rns_uniform_sample_param_3" "bgv_rns_uniform_sample_param_4" "bgv_rns_uniform_sample_param_5" := by
  check_abi rnsUniformSample_prog rnsUniformSample_kernel

/-! ## 2. Symbolic run -/

/-- Remainder block of the kernel; its result overwrites the candidate register `26`. -/
private def uniRem : RemPtxRegs :=
  { rU0 := 32, rU1 := 33, rD := 14, rV := 15, rS := 20,
    t0 := 34, t1 := 35, t2 := 36, t3 := 37, t4 := 38, t5 := 39, t6 := 40,
    t7 := 41, t8 := 42, t9 := 43, t10 := 44, t11 := 45, t12 := 46, t13 := 47,
    t14 := 48, t15 := 49, t16 := 50, t17 := 51, t18 := 52, t19 := 53, t20 := 54,
    t21 := 55, t22 := 56, t23 := 57, t24 := 58, t25 := 59, t26 := 26,
    swapSumLo := false, swapQHi1 := false }

/-- Registers no loop changes, plus the output index. -/
private def uniBase (N tr : ℕ) (lim p s d v oA cA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat tr), (7, oA), (8, UInt64.ofNat N), (11, lim), (12, 0), (13, p), (14, d), (15, v),
   (17, cA), (20, s &&& 63), (21, UInt64.ofNat k)]

private def uniOuter (N tr : ℕ) (lim p s d v oA cA : UInt64) (k : ℕ) (ab : Bool) : SymRegs :=
  (19, if ab = true then 1 else 0) :: uniBase N tr lim p s d v oA cA k

/-- Registers live at the head of trial `t`: accepted flag and candidate. -/
private def uniInner (N tr : ℕ) (lim p s d v oA cA : UInt64) (k t : ℕ) (ab : Bool) (acc : Bool × UInt64) :
    SymRegs :=
  (24, cA + UInt64.ofNat (8 * (k * tr + t))) :: (25, UInt64.ofNat t) :: (26, acc.2) ::
    (27, if acc.1 = true then 1 else 0) :: uniOuter N tr lim p s d v oA cA k ab

private theorem uni_skip (f : Bool) (u lim : UInt64) :
    ((if (if f = true then (1 : UInt64) else 0) = UInt64.ofNat 0 then (0 : UInt64) else 1) |||
      (if lim.toNat ≤ u.toNat then 1 else 0)) &&& 1 =
      if f = true ∨ lim.toNat ≤ u.toNat then 1 else 0 := by
  cases f <;> by_cases h : lim.toNat ≤ u.toNat <;> simp [h]

private theorem uni_inner_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N tr : ℕ} (htr : tr < 2 ^ 32) {lim oA cA : UInt64} {q k t : ℕ} {ab : Bool} (ht : t < tr)
    (r : ByteArray) (acc : Bool × UInt64) (hC : (P.env default).code = rnsUniformSample_kernel.body)
    (hrd : RdG P WL (cA + UInt64.ofNat (8 * (k * tr + t))) (wordAt r (k * tr + t)))
    {st : TState Reg} (h : Abs st 30 (uniInner N tr lim (modNormParams q).pow2s (modNormParams q).s
      (modNormParams q).d (modNormParams q).v oA cA k t ab acc)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (if t + 1 < tr then 30 else 69)
      (uniInner N tr lim (modNormParams q).pow2s (modNormParams q).s
        (modNormParams q).d (modNormParams q).v oA cA k (t + 1) ab (uniformTrialStep q lim r (k * tr) acc t)) := by
  have hstep : uniformTrialStep q lim r (k * tr) acc t =
      if acc.1 = true ∨ lim.toNat ≤ (wordAt r (k * tr + t)).toNat then acc
      else (true, remWord64 (modNormParams q).pow2s (modNormParams q).s (modNormParams q).d
        (modNormParams q).v (wordAt r (k * tr + t))) := by
    unfold uniformTrialStep wordAt
    dsimp only
    split_ifs <;> first | rfl | (exfalso; simp_all; try omega)
  rw [hstep]
  generalize wordAt r (k * tr + t) = u at *
  generalize (modNormParams q).pow2s = p at *
  generalize (modNormParams q).s = s at *
  generalize (modNormParams q).d = d at *
  generalize (modNormParams q).v = v at *
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) hC 4 [u]
    ((31, if acc.1 = true ∨ lim.toNat ≤ u.toNat then 1 else 0) :: (28, u) ::
      uniInner N tr lim p s d v oA cA k t ab acc) rfl
    ⟨hrd, congrArg some (uni_skip acc.1 u lim), by live⟩
  have hbr : ∃ s', Reach P WL s1 s' [] ∧ Abs s' 65 (uniInner N tr lim p s d v oA cA k t ab
      (if acc.1 = true ∨ lim.toNat ≤ u.toNat then acc else (true, remWord64 p s d v u))) := by
    by_cases hp : acc.1 = true ∨ lim.toNat ≤ u.toNat
    · rw [ite_eq_left hp] at h1 ⊢
      obtain ⟨a1, q1, g1⟩ := h1.taken (WL := WL) hC (t := 65) (r := 31) rfl rfl (by decide)
      exact ⟨a1, q1, (g1.tail rfl).tail rfl⟩
    · rw [ite_eq_right hp] at h1 ⊢
      obtain ⟨a1, q1, g1⟩ := h1.fall (WL := WL) hC (t := 65) (r := 31) rfl rfl
      obtain ⟨a2, q2, g2⟩ := g1.block (WL := WL) hC 2 []
        ((32, u * p) :: (33, hi64 u p) :: (24, cA + UInt64.ofNat (8 * (k * tr + t))) :: (25, UInt64.ofNat t) ::
          uniOuter N tr lim p s d v oA cA k ab) rfl (by live)
      have hreg : ∀ r ∈ [32, 33, 24, 25, 19, 4, 7, 8, 11, 12, 13, 14, 15, 17, 20, 21], r ∉ uniRem.written := by
        decide
      obtain ⟨a3, q3, g3⟩ := g2.remOf hC uniRem (by decide) rfl
        (fun kv hkv => hreg _ (List.mem_map_of_mem hkv)) rfl rfl rfl rfl rfl
      rw [rem_word] at g3
      obtain ⟨a4, q4, g4⟩ := g3.block (WL := WL) hC 1 []
        (uniInner N tr lim p s d v oA cA k t ab (true, remWord64 p s d v u)) rfl (by live)
      exact ⟨a4, q1.andThen (q2.andThen (q3.andThen q4)), g4⟩
  obtain ⟨s2, r2, h2⟩ := hbr
  generalize (if acc.1 = true ∨ lim.toNat ≤ u.toNat then acc else _) = acc' at h2 ⊢
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) hC 3 []
    ((60, if t + 1 < tr then 1 else 0) :: uniInner N tr lim p s d v oA cA k (t + 1) ab acc') rfl
    ⟨congrArg some (latch_flag ht htr), congrArg some (ptr_step cA (k * tr + t)), congrArg some (idx_step t),
      by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.latch (WL := WL) hC (t := 30) rfl rfl
  exact ⟨s4, r1.andThen (r2.andThen (r3.andThen r4)), h4.tail rfl⟩

private theorem uni_abort (ab f : Bool) :
    (if (if (if f = true then (1 : UInt64) else 0) = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0
      then (if ab = true then (1 : UInt64) else 0) else 1) = if (ab || !f) = true then 1 else 0 := by
  cases ab <;> cases f <;> decide

private theorem uni_outer_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N tr : ℕ} (hN : N ≤ 65536) (htr1 : 1 ≤ tr) (htr : tr ≤ 512) {lim oA cA : UInt64}
    {q k : ℕ} {ab : Bool} (hk : k < N)
    (r : ByteArray) (hC : (P.env default).code = rnsUniformSample_kernel.body)
    (hrd : ∀ t < tr, RdG P WL (cA + UInt64.ofNat (8 * (k * tr + t))) (wordAt r (k * tr + t)))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 24 (uniOuter N tr lim (modNormParams q).pow2s (modNormParams q).s
      (modNormParams q).d (modNormParams q).v oA cA k ab)) :
    ∃ st', Reach P WL st st' [(k, (uniformCoeffRaw q lim r (k * tr) tr).2)] ∧
      Abs st' (if k + 1 < N then 24 else 77) (uniOuter N tr lim (modNormParams q).pow2s (modNormParams q).s
        (modNormParams q).d (modNormParams q).v oA cA (k + 1) (ab || !(uniformCoeffRaw q lim r (k * tr) tr).1)) := by
  have hkt : k * tr < 2 ^ 60 :=
    lt_of_le_of_lt (Nat.mul_le_mul (show k ≤ 65536 by omega) htr) (by decide)
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) hC 6 []
    (uniInner N tr lim (modNormParams q).pow2s (modNormParams q).s
      (modNormParams q).d (modNormParams q).v oA cA k 0 ab (false, 0)) rfl
    ⟨by
      rw [Nat.add_zero, ← shl64_ofNat hkt, UInt64.ofNat_mul]; rfl, by live⟩
  obtain ⟨s2, r2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := tr)
    (fun t st => Abs st (if t < tr then 30 else 69) (uniInner N tr lim (modNormParams q).pow2s (modNormParams q).s
      (modNormParams q).d (modNormParams q).v oA cA k t ab (uniformCoeffRaw q lim r (k * tr) t)))
    (fun t ht st hst => by
      rw [uniformCoeffRaw_succ]
      exact uni_inner_step (by omega) ht r _ hC (hrd t ht) (by rwa [ite_eq_left ht] at hst))
    (by rw [ite_eq_left (show 0 < tr by omega)]; exact h1)
  rw [ite_eq_right (Nat.lt_irrefl tr)] at h2
  generalize uniformCoeffRaw q lim r (k * tr) tr = acc at h2 ⊢
  generalize (modNormParams q).pow2s = p at *
  generalize (modNormParams q).s = s at *
  generalize (modNormParams q).d = d at *
  generalize (modNormParams q).v = v at *
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) hC 4 []
    ((63, oA + UInt64.ofNat (8 * k)) :: (26, acc.2) :: uniOuter N tr lim p s d v oA cA k (ab || !acc.1)) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, rfl, congrArg some (uni_abort ab acc.1), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, r5, h5⟩ := h4.block (WL := WL) hC 2 []
    ((64, if k + 1 < N then 1 else 0) :: uniOuter N tr lim p s d v oA cA (k + 1) (ab || !acc.1)) rfl
    ⟨congrArg some (latch_flag hk (by omega)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, r6, h6⟩ := h5.latch (WL := WL) hC (t := 24) rfl rfl
  exact ⟨s6, r1.andThen (r2.andThen (r3.andThen ((r4.andThen' r5).andThen' r6))), h6.tail rfl⟩

theorem rnsUniformSample_ptx_terminates (p : RnsUniformParam)
    (hfits : rnsUniformSampleFits p)
    (coins : ByteArray) (hCoinSz : coins.size = 8 * (p.N * p.trials)) :
    ptxSemantics.Terminates rnsUniformSample_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.q, UInt64.ofNat p.trials,
       UInt64.ofNat (uniformLimit p.w p.q),
       (modNormParams p.q).pow2s, (modNormParams p.q).s,
       (modNormParams p.q).d, (modNormParams p.q).v]
      0 1 Fin.elim0 Fin.elim0 coins (fun _ => 8 * p.N) (fun _ => 8) 0 []
      (rawUniformStatus p coins) (fun _ => rawUniformOut p coins) := by
  obtain ⟨hN1, hNle, hq3, _, h2q, hw, htr1, htrle⟩ := hfits
  rw [show (Fin.elim0 : Fin 0 → ℕ) = fun _ => 8 from funext fun i => i.elim0]
  refine terminates_of_reach_coins uni_ok (N := p.N) _ Fin.elim0 (fun i => i.elim0) coins _
    (fun k => (uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) coins (k * p.trials) p.trials).2) _
    (ofWords_size _ _)
    (fun o ho => by simp only [rawUniformOut, ofWords, Array.getElem_ofFn]) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) X.code 10
    [pA, oD, cA, UInt64.ofNat p.trials, outA, UInt64.ofNat p.N]
    [(9, 0), (4, UInt64.ofNat p.trials), (7, outA), (8, UInt64.ofNat p.N), (3, pA), (2, cA)]
    rfl
    ⟨X.p0, X.p2, X.p4, X.prm 2 (by simp), X.outD, X.prm 0 (by simp),
      congrArg some (nz_flag hN1 (by omega)), by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.fall (WL := WL) X.code (t := 91) rfl rfl
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) X.code 1 []
    [(10, 0), (4, UInt64.ofNat p.trials), (7, outA), (8, UInt64.ofNat p.N), (3, pA), (2, cA)]
    rfl ⟨congrArg some (nz_flag htr1 (by omega)), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.fall (WL := WL) X.code (t := 80) rfl rfl
  obtain ⟨s5, r5, h5⟩ := h4.block (WL := WL) X.code 11
    [UInt64.ofNat (uniformLimit p.w p.q), (modNormParams p.q).pow2s, (modNormParams p.q).d,
      (modNormParams p.q).v, (modNormParams p.q).s]
    (uniOuter p.N p.trials (UInt64.ofNat (uniformLimit p.w p.q)) (modNormParams p.q).pow2s (modNormParams p.q).s
      (modNormParams p.q).d (modNormParams p.q).v outA cA 0 false) rfl
    ⟨X.prm 3 (by simp), X.prm 4 (by simp), X.prm 6 (by simp), X.prm 7 (by simp), X.prm 5 (by simp),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (low32_and63 _), rfl, trivial⟩
  obtain ⟨s6, r6, h6⟩ := Reach.loop (P := P) (WL := WL) (n := p.N)
    (fun k st => Abs st (if k < p.N then 24 else 77)
      (uniOuter p.N p.trials (UInt64.ofNat (uniformLimit p.w p.q)) (modNormParams p.q).pow2s (modNormParams p.q).s
        (modNormParams p.q).d (modNormParams p.q).v outA cA k (uniformAbortedPrefix p coins k))) _
    (fun k hk st hst => by
      rw [uniformAbortedPrefix_succ]
      exact uni_outer_step hNle htr1 htrle hk coins X.code
        (fun t ht => X.coinW _ (by
          have h1 : (k + 1) * p.trials ≤ p.N * p.trials := Nat.mul_le_mul_right _ hk
          have h2 : (k + 1) * p.trials = k * p.trials + p.trials := by ring
          omega))
        (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < p.N by omega)]; exact h5)
  rw [ite_eq_right (Nat.lt_irrefl p.N)] at h6
  have r06 := r1.andThen (r2.andThen (r3.andThen (r4.andThen (r5.andThen r6))))
  unfold rawUniformStatus
  cases hab : uniformAbortedPrefix p coins p.N <;> rw [hab] at h6
  · obtain ⟨s7, r7, h7⟩ := h6.block (WL := WL) X.code 1 [] [(65, 1)] rfl (by live)
    obtain ⟨s8, r8, h8⟩ := h7.taken (WL := WL) X.code (t := 91) rfl rfl (by decide)
    exact ⟨s8, 91, _, (r06.andThen' r7).andThen' r8, h8, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨s7, r7, h7⟩ := h6.block (WL := WL) X.code 1 [] [(65, 0)] rfl (by live)
    obtain ⟨s8, r8, h8⟩ := h7.fall (WL := WL) X.code (t := 91) rfl rfl
    obtain ⟨s9, r9, h9⟩ := h8.jump (WL := WL) X.code (t := 87) rfl
    obtain ⟨sA', rA, hA⟩ := h9.block (WL := WL) X.code 3 [sA] [(70, sA), (71, 1)] rfl ⟨X.p5, by live⟩
    exact ⟨sA', 90, _, (((r06.andThen' r7).andThen' r8).andThen' r9).andThen' rA, hA,
      Or.inr ⟨rfl, _, _, rfl, rfl, rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU
