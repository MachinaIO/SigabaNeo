import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.ModDown
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

private theorem modDown_ok : KernelOk rnsModDownLimb_prog.decoded rnsModDownLimb_kernel.body
    "bgv_rns_mod_down_limb_param_0" "bgv_rns_mod_down_limb_param_1" "bgv_rns_mod_down_limb_param_2" "bgv_rns_mod_down_limb_param_3" "bgv_rns_mod_down_limb_param_4" "bgv_rns_mod_down_limb_param_5" := by
  check_abi rnsModDownLimb_prog rnsModDownLimb_kernel

/-! ## 2. Symbolic run -/

/-- Registers live at the head of iteration `k`. -/
private def mdInv (N : ℕ) (qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, qk), (5, pK), (6, dK), (7, vK), (8, UInt64.ofNat N), (10, t), (11, UInt64.ofNat k), (12, ti),
   (13, mi), (14, hM), (15, pM), (16, dM), (17, vM), (27, oA + UInt64.ofNat (8 * k)),
   (28, i1 + UInt64.ofNat (8 * k)), (29, i0 + UInt64.ofNat (8 * k)), (30, sM &&& 63), (31, sK &&& 63)]

private theorem md_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32)
    {qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA xk xm : UInt64} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = rnsModDownLimb_kernel.body)
    (hrd0 : RdG P WL (i0 + UInt64.ofNat (8 * k)) xk) (hrd1 : RdG P WL (i1 + UInt64.ofNat (8 * k)) xm)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 33 (mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k)) :
    ∃ st', Reach P WL st st' [(k, rawModDownWord qk t ti mi hM pM sM dM vM pK sK dK vK xk xm)] ∧
      Abs st' (if k + 1 < N then 33 else 189)
        (mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA (k + 1)) := by
  -- `u`
  obtain ⟨s1, r1, h1⟩ := h.block hC 12 [xk, xm]
    ((32, xk) :: (40, (xm * ti + hM) * pM) ::
      (43, (hi64 xm ti + (if (xm * ti + hM).toNat < (xm * ti).toNat then 1 else 0)) * pM +
        hi64 (xm * ti + hM) pM) ::
      mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl
    ⟨hrd0, hrd1, rfl, rfl,
      congrArg (fun c => some ((hi64 xm ti + c) * pM + hi64 (xm * ti + hM) pM)) (ite_ne_zero_selp _ 1 0),
      by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.rem hC 40 43 16 17 30 44 false true rfl rfl rfl rfl rfl rfl rfl rfl
  generalize hu : remU128NormLimb _ _ sM dM vM = u at h2
  -- `|u - hM| mod qk`
  obtain ⟨s3, r3, h3⟩ := h2.block hC 6 []
    ((32, xk) :: (71, if hM.toNat ≤ u.toNat then 1 else 0) ::
      (75, (if hM.toNat ≤ u.toNat then u - hM else hM - u) * pK) ::
      (76, hi64 (if hM.toNat ≤ u.toNat then u - hM else hM - u) pK) ::
      mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl
    ⟨rfl, rfl, congrArg (fun c => some (c * pK)) (ite_ne_zero_selp _ _ _),
      congrArg (fun c => some (hi64 c pK)) (ite_ne_zero_selp _ _ _), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.rem hC 75 76 6 7 31 77 true false rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_word] at h4
  generalize hx : remWord64 pK sK dK vK _ = x at h4
  -- `t * |u - hM| mod qk`
  obtain ⟨s5, r5, h5⟩ := h4.block hC 6 []
    ((32, xk) :: (71, if hM.toNat ≤ u.toNat then 1 else 0) ::
      (106, x * t * pK) :: (109, hi64 (x * t) pK + hi64 t x * pK) ::
      mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl (by live)
  obtain ⟨s6, r6, h6⟩ := h5.rem hC 106 109 6 7 31 110 true true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul'] at h6
  generalize hy : mulRemWord64 pK sK dK vK x t = y at h6
  -- the two branches
  have hbr : ∃ s, Reach P WL s6 s [] ∧ Abs s 149
      ((140, if hM.toNat ≤ u.toNat then (xk - y) + (if xk.toNat < y.toNat then qk else 0)
        else (y + xk) - (if (y + xk).toNat < qk.toNat then 0 else qk)) ::
        mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) := by
    by_cases hp : hM.toNat ≤ u.toNat
    · rw [ite_eq_left hp] at h6 ⊢
      obtain ⟨a1, q1, g1⟩ := h6.taken hC (t := 140) (r := 71) rfl rfl (by decide)
      obtain ⟨a2, q2, g2⟩ := g1.block hC 4 []
        ((140, (xk - y) + (if xk.toNat < y.toNat then qk else 0)) ::
          mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl
        ⟨congrArg (fun c => some (xk - y + c)) (ite_ne_zero_selp _ _ _), by live⟩
      obtain ⟨a3, q3, g3⟩ := g2.jump (WL := WL) hC (t := 149) rfl
      exact ⟨a3, q1.andThen (q2.andThen q3), g3⟩
    · rw [ite_eq_right hp] at h6 ⊢
      obtain ⟨a1, q1, g1⟩ := h6.fall (WL := WL) hC (t := 140) (r := 71) rfl rfl
      obtain ⟨a2, q2, g2⟩ := g1.jump (WL := WL) hC (t := 145) rfl
      obtain ⟨a3, q3, g3⟩ := g2.block hC 4 []
        ((140, (y + xk) - (if (y + xk).toNat < qk.toNat then 0 else qk)) ::
          mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl
        ⟨congrArg (fun c => some (y + xk - c)) (ite_ne_zero_selp _ _ _), by live⟩
      exact ⟨a3, q1.andThen (q2.andThen q3), g3⟩
  obtain ⟨s7, r7, h7⟩ := hbr
  generalize hz : (if hM.toNat ≤ u.toNat then _ else _ : UInt64) = z at h7
  -- `adj * M⁻¹ mod qk`
  obtain ⟨s8, r8, h8⟩ := h7.block hC 6 []
    ((145, z * mi * pK) :: (149, hi64 (z * mi) pK + hi64 z mi * pK) ::
      mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA k) rfl (by live)
  obtain ⟨s9, r9, h9⟩ := h8.rem hC 145 149 6 7 31 150 false true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul] at h9
  have hw : mulRemWord64 pK sK dK vK z mi = rawModDownWord qk t ti mi hM pM sM dM vM pK sK dK vK xk xm := by
    subst hz hy hx hu; rfl
  rw [hw] at h9
  obtain ⟨sA, rA, hA⟩ := h9.store hC k rfl rfl rfl hwr
  obtain ⟨sB, rB, hB⟩ := hA.block hC 5 []
    ((177, if k + 1 < N then 1 else 0) ::
      mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK i0 i1 oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN), rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (idx_step k),
      rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (ptr_step oA k), congrArg some (ptr_step i1 k),
      congrArg some (ptr_step i0 k), rfl, rfl, trivial⟩
  obtain ⟨sD, rD, hD⟩ := hB.latch (WL := WL) hC (t := 33) rfl rfl
  exact ⟨sD, r1.andThen (r2.andThen (r3.andThen (r4.andThen (r5.andThen (r6.andThen (r7.andThen
    (r8.andThen (r9.andThen ((rA.andThen' rB).andThen' rD))))))))), hD.tail rfl⟩

theorem rnsModDownLimb_ptx_terminates (p : RnsModDownParam) (hfits : rnsModDownLimbFits p)
    (inViews : Fin 2 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) (hsz1 : (inViews ⟨1, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsModDownLimb_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.qk, UInt64.ofNat p.M, UInt64.ofNat p.t,
       UInt64.ofNat (Nat.gcdA p.t p.M % (p.M : ℤ) |>.toNat),
       UInt64.ofNat (Nat.gcdA p.M p.qk % (p.qk : ℤ) |>.toNat), UInt64.ofNat (p.M / 2),
       (modNormParams p.M).pow2s, (modNormParams p.M).s, (modNormParams p.M).d, (modNormParams p.M).v,
       (modNormParams p.qk).pow2s, (modNormParams p.qk).s, (modNormParams p.qk).d, (modNormParams p.qk).v]
      2 1 inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawModDownOut p (inViews ⟨0, by decide⟩) (inViews ⟨1, by decide⟩)) := by
  obtain ⟨hN1, hNle, -⟩ := hfits
  have hN32 : p.N < 2 ^ 32 := by omega
  refine terminates_of_reach modDown_ok (N := p.N) _ inViews (Fin.forall_fin_two.mpr ⟨hsz0, hsz1⟩)
    (fun k => rawModDownWord (UInt64.ofNat p.qk) (UInt64.ofNat p.t)
      (UInt64.ofNat (Nat.gcdA p.t p.M % (p.M : ℤ) |>.toNat))
      (UInt64.ofNat (Nat.gcdA p.M p.qk % (p.qk : ℤ) |>.toNat)) (UInt64.ofNat (p.M / 2))
      (modNormParams p.M).pow2s (modNormParams p.M).s (modNormParams p.M).d (modNormParams p.M).v
      (modNormParams p.qk).pow2s (modNormParams p.qk).s (modNormParams p.qk).d (modNormParams p.qk).v
      (wordAt (inViews ⟨0, by decide⟩) k) (wordAt (inViews ⟨1, by decide⟩) k)) _
    (rawModDownOut_size _ _ _) (fun o ho => by simp only [rawModDownOut, ofWords, Array.getElem_ofFn]; rfl) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  generalize (modNormParams p.qk).pow2s = pK at *
  generalize (modNormParams p.qk).s = sK at *
  generalize (modNormParams p.qk).d = dK at *
  generalize (modNormParams p.qk).v = vK at *
  generalize (modNormParams p.M).pow2s = pM at *
  generalize (modNormParams p.M).s = sM at *
  generalize (modNormParams p.M).d = dM at *
  generalize (modNormParams p.M).v = vM at *
  generalize UInt64.ofNat (Nat.gcdA p.t p.M % (p.M : ℤ) |>.toNat) = ti at *
  generalize UInt64.ofNat (Nat.gcdA p.M p.qk % (p.qk : ℤ) |>.toNat) = mi at *
  generalize UInt64.ofNat (p.M / 2) = hM at *
  generalize UInt64.ofNat p.M = mM at *
  generalize UInt64.ofNat p.qk = qk at *
  generalize UInt64.ofNat p.t = t at *
  generalize p.N = N at *
  obtain ⟨s1, r1, h1⟩ := h.block X.code 10 [pA, iD, oD, qk, pK, dK, vK, UInt64.ofNat N]
    [(9, 0), (8, UInt64.ofNat N), (4, qk), (5, pK), (6, dK), (7, vK), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 1 (by simp), X.prm 11 (by simp), X.prm 13 (by simp), X.prm 14 (by simp),
      X.prm 0 (by simp), congrArg some (nz_flag hN1 hN32), by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.fall (WL := WL) X.code (t := 189) rfl rfl
  obtain ⟨s3, r3, h3⟩ := h2.block X.code 22
    [t, ti, mi, hM, pM, dM, vM, inA ⟨0, by decide⟩, inA ⟨1, by decide⟩, outA, sM, sK]
    (mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA 0) rfl
    ⟨X.prm 3 (by simp), X.prm 4 (by simp), X.prm 5 (by simp), X.prm 6 (by simp), X.prm 7 (by simp),
      X.prm 9 (by simp), X.prm 10 (by simp), X.inD ⟨0, by decide⟩, X.inD ⟨1, by decide⟩, X.outD,
      X.prm 8 (by simp), X.prm 12 (by simp),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [look], by simp [look], by simp [look],
      congrArg some (low32_and63 sM), congrArg some (low32_and63 sK), trivial⟩
  obtain ⟨s4, r4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 33 else 189)
      (mdInv N qk t ti mi hM pM sM dM vM pK sK dK vK (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA k)) _
    (fun k hk st hst => md_step hN32 hk X.code (X.rd ⟨0, by decide⟩ k hk) (X.rd ⟨1, by decide⟩ k hk)
      (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < N by omega)]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 189, _, r1.andThen (r2.andThen (r3.andThen r4)), h4, rfl⟩

end SigabaNeo.Lattices.GPU
