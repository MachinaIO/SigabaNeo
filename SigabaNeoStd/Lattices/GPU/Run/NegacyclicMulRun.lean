import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.NegacyclicMul
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

private theorem mul_ok : KernelOk rnsNegacyclicMul_prog.decoded rnsNegacyclicMul_kernel.body
    "bgv_rns_negacyclic_mul_param_0" "bgv_rns_negacyclic_mul_param_1" "bgv_rns_negacyclic_mul_param_2" "bgv_rns_negacyclic_mul_param_3" "bgv_rns_negacyclic_mul_param_4" "bgv_rns_negacyclic_mul_param_5" := by
  check_abi rnsNegacyclicMul_prog rnsNegacyclicMul_kernel

/-! ## 2. Symbolic run -/

/-- Registers live at the head of output iteration `k`. -/
private def mulOuter (N : ℕ) (q p s d v i0 i1 oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, q), (5, p), (6, d), (7, v), (8, UInt64.ofNat N), (12, UInt64.ofNat k), (14, i1), (19, oA),
   (20, i0), (21, s &&& 63)]

/-- Registers live at the head of inner iteration `j`, with accumulator `acc`. -/
private def mulInner (N : ℕ) (q p s d v i0 i1 oA : UInt64) (k j : ℕ) (acc : UInt64) : SymRegs :=
  (29, acc) :: (22, UInt64.ofNat j) :: (25, i1 + UInt64.ofNat (8 * (k + N)) - UInt64.ofNat (8 * j)) ::
    (27, i1 + UInt64.ofNat (8 * k) - UInt64.ofNat (8 * j)) :: (28, i0 + UInt64.ofNat (8 * j)) ::
    mulOuter N q p s d v i0 i1 oA k

private theorem mul_inner_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32) {q p s d v i0 i1 oA acc a b : UInt64} {k j : ℕ}
    (hk : k < N) (hj : j < N)
    (hC : (P.env default).code = rnsNegacyclicMul_kernel.body)
    (hrd0 : RdG P WL (i0 + UInt64.ofNat (8 * j)) a)
    (hrd1 : RdG P WL (i1 + UInt64.ofNat (8 * (if k < j then k + N - j else k - j))) b)
    {st : TState Reg} (h : Abs st 31 (mulInner N q p s d v i0 i1 oA k j acc)) :
    ∃ st', Reach P WL st st' [] ∧
      Abs st' (if j + 1 < N then 31 else 118)
        (mulInner N q p s d v i0 i1 oA k (j + 1) (rawMulStepWord q p s d v a b acc (decide (k < j)))) := by
  obtain ⟨s1, r1, h1⟩ := h.block hC 2 [a]
    ((31, if k < j then 1 else 0) :: (30, a) :: mulInner N q p s d v i0 i1 oA k j acc) rfl
    ⟨hrd0, by
      have hh := ofNat_lt_iff (show k < 2 ^ 64 by omega) (show j < 2 ^ 64 by omega)
      simp only [← hh]; rfl, by live⟩
  have hbr : ∃ s', Reach P WL s1 s' [] ∧ Abs s' 112
      (mulInner N q p s d v i0 i1 oA k j (rawMulStepWord q p s d v a b acc (decide (k < j)))) := by
    by_cases hp : k < j
    · rw [ite_eq_left hp] at h1 hrd1
      rw [← ptr_sub _ (by omega)] at hrd1
      obtain ⟨a1, q1, g1⟩ := h1.taken (WL := WL) hC (t := 35) (r := 31) rfl rfl (by decide)
      obtain ⟨a2, q2, g2⟩ := g1.block hC 7 [b]
        ((35, b * a * p) :: (38, hi64 (b * a) p + hi64 a b * p) ::
          mulInner N q p s d v i0 i1 oA k j acc) rfl ⟨hrd1, by live⟩
      obtain ⟨a3, q3, g3⟩ := g2.rem hC 35 38 6 7 21 39 false true rfl rfl rfl rfl rfl rfl rfl rfl
      rw [rem_mul'] at g3
      obtain ⟨a4, q4, g4⟩ := g3.block hC 4 []
        (mulInner N q p s d v i0 i1 oA k j (rawMulStepWord q p s d v a b acc true)) rfl
        ⟨congrArg (fun c => some (acc - _ + c)) (ite_ne_zero_selp _ _ _), by live⟩
      obtain ⟨a5, q5, g5⟩ := g4.jump (WL := WL) hC (t := 112) rfl
      rw [decide_eq_true hp]
      exact ⟨a5, q1.andThen (q2.andThen (q3.andThen (q4.andThen q5))), g5⟩
    · rw [ite_eq_right hp] at h1 hrd1
      rw [← ptr_sub _ (by omega)] at hrd1
      obtain ⟨a1, q1, g1⟩ := h1.fall (WL := WL) hC (t := 35) (r := 31) rfl rfl
      obtain ⟨a2, q2, g2⟩ := g1.jump (WL := WL) hC (t := 74) rfl
      obtain ⟨a3, q3, g3⟩ := g2.block hC 7 [b]
        ((72, b * a * p) :: (75, hi64 (b * a) p + hi64 a b * p) ::
          mulInner N q p s d v i0 i1 oA k j acc) rfl ⟨hrd1, by live⟩
      obtain ⟨a4, q4, g4⟩ := g3.rem hC 72 75 6 7 21 76 false true rfl rfl rfl rfl rfl rfl rfl rfl
      rw [rem_mul'] at g4
      obtain ⟨a5, q5, g5⟩ := g4.block hC 4 []
        (mulInner N q p s d v i0 i1 oA k j (rawMulStepWord q p s d v a b acc false)) rfl
        ⟨congrArg (fun c => some (_ + acc - c)) (ite_ne_zero_selp _ _ _), by live⟩
      rw [decide_eq_false hp]
      exact ⟨a5, q1.andThen (q2.andThen (q3.andThen (q4.andThen q5))), g5⟩
  obtain ⟨s2, r2, h2⟩ := hbr
  generalize rawMulStepWord q p s d v a b acc (decide (k < j)) = acc' at h2 ⊢
  obtain ⟨s3, r3, h3⟩ := h2.block hC 5 []
    ((106, if j + 1 < N then 1 else 0) :: mulInner N q p s d v i0 i1 oA k (j + 1) acc') rfl
    ⟨congrArg some (latch_flag hj hN), rfl, congrArg some (idx_step j), congrArg some (ptr_down _ j),
      congrArg some (ptr_down _ j), congrArg some (ptr_step i0 j), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.latch (WL := WL) hC (t := 31) rfl rfl
  exact ⟨s4, r1.andThen (r2.andThen (r3.andThen r4)), h4.tail rfl⟩

private theorem mul_outer_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32) {q p s d v i0 i1 oA : UInt64} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = rnsNegacyclicMul_kernel.body) (aView bView : ByteArray)
    (hrd0 : ∀ j < N, RdG P WL (i0 + UInt64.ofNat (8 * j)) (wordAt aView j))
    (hrd1 : ∀ j < N, RdG P WL (i1 + UInt64.ofNat (8 * j)) (wordAt bView j))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 23 (mulOuter N q p s d v i0 i1 oA k)) :
    ∃ st', Reach P WL st st' [(k, rawMulAcc N k q p s d v aView bView N)] ∧
      Abs st' (if k + 1 < N then 23 else 124) (mulOuter N q p s d v i0 i1 oA (k + 1)) := by
  obtain ⟨s1, r1, h1⟩ := h.block hC 8 [] (mulInner N q p s d v i0 i1 oA k 0 0) rfl
    ⟨rfl, rfl, by
      have e : i1 + UInt64.ofNat (8 * (k + N)) - UInt64.ofNat (8 * 0) =
          i1 + shl64 (UInt64.ofNat k + UInt64.ofNat N) (UInt64.ofNat 3) := by
        rw [← UInt64.ofNat_add, shl64_ofNat (by omega)]; simp
      rw [e]; rfl, by
      have e : i1 + UInt64.ofNat (8 * k) - UInt64.ofNat (8 * 0) =
          i1 + shl64 (UInt64.ofNat k) (UInt64.ofNat 3) := by
        rw [shl64_ofNat (by omega)]; simp
      rw [e]; rfl, by
      have e : i0 + UInt64.ofNat (8 * 0) = i0 := by simp
      rw [e]; rfl, by live⟩
  obtain ⟨s2, r2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := N)
    (fun j st => Abs st (if j < N then 31 else 118)
      (mulInner N q p s d v i0 i1 oA k j (rawMulAcc N k q p s d v aView bView j)))
    (fun j hj st hst => mul_inner_step hN hk hj hC (hrd0 j hj)
      (hrd1 _ (by split_ifs <;> omega)) (by rwa [ite_eq_left hj] at hst))
    (by rw [ite_eq_left (show 0 < N by omega)]; exact h1)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h2
  generalize rawMulAcc N k q p s d v aView bView N = acc at h2 ⊢
  obtain ⟨s3, r3, h3⟩ := h2.block hC 2 []
    ((108, oA + UInt64.ofNat (8 * k)) :: (29, acc) :: mulOuter N q p s d v i0 i1 oA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, r5, h5⟩ := h4.block hC 2 []
    ((109, if k + 1 < N then 1 else 0) :: mulOuter N q p s d v i0 i1 oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN), rfl, rfl, rfl, rfl, rfl, congrArg some (idx_step k), by live⟩
  obtain ⟨s6, r6, h6⟩ := h5.latch (WL := WL) hC (t := 23) rfl rfl
  exact ⟨s6, r1.andThen (r2.andThen (r3.andThen ((r4.andThen' r5).andThen' r6))), h6.tail rfl⟩

theorem rnsNegacyclicMul_ptx_terminates (p : RnsLimbParam)
    (hfits : rnsLimbFits p) (inViews : Fin 2 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) (hsz1 : (inViews ⟨1, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsNegacyclicMul_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.q,
       (modNormParams p.q).pow2s, (modNormParams p.q).s, (modNormParams p.q).d, (modNormParams p.q).v]
      2 1 inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawMulOut p.N (UInt64.ofNat p.q) (modNormParams p.q).pow2s
        (modNormParams p.q).s (modNormParams p.q).d (modNormParams p.q).v
        (inViews ⟨0, by decide⟩) (inViews ⟨1, by decide⟩)) := by
  obtain ⟨hN1, hNle, -⟩ := hfits
  generalize (modNormParams p.q).pow2s = pw
  generalize (modNormParams p.q).s = s
  generalize (modNormParams p.q).d = d
  generalize (modNormParams p.q).v = v
  generalize UInt64.ofNat p.q = q
  generalize p.N = N at *
  have hN32 : N < 2 ^ 32 := by omega
  refine terminates_of_reach mul_ok (N := N) _ inViews (Fin.forall_fin_two.mpr ⟨hsz0, hsz1⟩)
    (fun k => rawMulAcc N k q pw s d v (inViews ⟨0, by decide⟩) (inViews ⟨1, by decide⟩) N) _
    (rawMulOut_size _ _ _ _ _ _ _ _) (fun o ho => by simp only [rawMulOut, ofWords, Array.getElem_ofFn]) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  obtain ⟨s1, r1, h1⟩ := h.block X.code 10 [pA, iD, oD, q, pw, d, v, UInt64.ofNat N]
    [(9, 0), (8, UInt64.ofNat N), (4, q), (5, pw), (6, d), (7, v), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 1 (by simp), X.prm 2 (by simp), X.prm 4 (by simp), X.prm 5 (by simp),
      X.prm 0 (by simp), congrArg some (nz_flag hN1 hN32), by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.fall (WL := WL) X.code (t := 124) rfl rfl
  obtain ⟨s3, r3, h3⟩ := h2.block X.code 12 [inA ⟨0, by decide⟩, inA ⟨1, by decide⟩, outA, s]
    (mulOuter N q pw s d v (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA 0) rfl
    ⟨X.inD ⟨0, by decide⟩, X.inD ⟨1, by decide⟩, X.outD, X.prm 3 (by simp),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (low32_and63 s), trivial⟩
  obtain ⟨s4, r4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 23 else 124)
      (mulOuter N q pw s d v (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA k)) _
    (fun k hk st hst => mul_outer_step hN32 hk X.code _ _ (X.rd ⟨0, by decide⟩) (X.rd ⟨1, by decide⟩)
      (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < N by omega)]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 124, _, r1.andThen (r2.andThen (r3.andThen r4)), h4, rfl⟩

end SigabaNeo.Lattices.GPU
