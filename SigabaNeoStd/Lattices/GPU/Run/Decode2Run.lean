import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Decode2
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

set_option maxRecDepth 16384 in
private theorem decode2_ok : KernelOk rnsDecode2Limb_prog.decoded rnsDecode2Limb_kernel.body
    "bgv_rns_decode_2limb_param_0" "bgv_rns_decode_2limb_param_1" "bgv_rns_decode_2limb_param_2" "bgv_rns_decode_2limb_param_3" "bgv_rns_decode_2limb_param_4" "bgv_rns_decode_2limb_param_5" := by
  check_abi rnsDecode2Limb_prog rnsDecode2Limb_kernel

/-! ## 2. Symbolic run -/

/-- Registers live at the head of iteration `k`. -/
private def d2Inv (N : ℕ) (q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA : UInt64) (k : ℕ) :
    SymRegs :=
  [(4, UInt64.ofNat N), (6, q0), (7, UInt64.ofNat k), (8, q1), (9, t), (10, sc), (11, qi), (12, q0T),
   (13, qT), (14, h1), (15, p1), (16, d1), (17, v1), (18, pT), (19, dT), (20, vT),
   (30, oA + UInt64.ofNat (8 * k)), (31, i1 + UInt64.ofNat (8 * k)), (32, i0 + UInt64.ofNat (8 * k)),
   (33, s1 &&& 63), (34, sT &&& 63)]

/-- The predicate register of the sign test. -/
private theorem sign_flag (A B D : Prop) [Decidable A] [Decidable B] [Decidable D] :
    ((if A then (1 : UInt64) else 0) ||| (((if D then 1 else 0) &&& (if B then 1 else 0)) &&& 1)) &&& 1 =
      if (decide A || (decide B && decide D)) = true then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> simp [hA, hB, hD]

private theorem d2_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32)
    {q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA a0 a1 : UInt64} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = rnsDecode2Limb_kernel.body)
    (hrd0 : RdG P WL (i0 + UInt64.ofNat (8 * k)) a0) (hrd1 : RdG P WL (i1 + UInt64.ofNat (8 * k)) a1)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 36 (d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k)) :
    ∃ st', Reach P WL st st' [(k, rawDecode2Word q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT a0 a1)] ∧
      Abs st' (if k + 1 < N then 36 else 250) (d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA (k + 1)) := by
  -- `a0 mod q1`
  obtain ⟨s1', r1, g1⟩ := h.block hC 3 [a0]
    ((35, a0) :: (36, a0 * p1) :: (37, hi64 a0 p1) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl ⟨hrd0, by live⟩
  obtain ⟨s2, r2, g2⟩ := g1.rem hC 36 37 16 17 33 38 false false rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_word] at g2
  generalize hr : remWord64 p1 s1 d1 v1 a0 = r at g2
  -- `k = (a1 - a0) * q0⁻¹ mod q1`
  have hE : (if (if a1.toNat < r.toNat then (1 : UInt64) else 0) = 0 then 0 else q1) + (a1 - r) =
      (a1 - r) + (if a1.toNat < r.toNat then q1 else 0) := by
    rw [ite_ne_zero_selp, UInt64.add_comm]
  obtain ⟨s3, r3, g3⟩ := g2.block hC 11 [a1]
    ((35, a0) :: (72, ((a1 - r) + (if a1.toNat < r.toNat then q1 else 0)) * qi * p1) ::
      (75, hi64 (((a1 - r) + (if a1.toNat < r.toNat then q1 else 0)) * qi) p1 +
        hi64 ((a1 - r) + (if a1.toNat < r.toNat then q1 else 0)) qi * p1) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl
    ⟨hrd1, rfl, congrArg (fun c => some (c * qi * p1)) hE,
      congrArg (fun c => some (hi64 (c * qi) p1 + hi64 c qi * p1)) hE, by live⟩
  obtain ⟨s4, r4, g4⟩ := g3.rem hC 72 75 16 17 33 76 true true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul] at g4
  generalize hκ : mulRemWord64 p1 s1 d1 v1 _ qi = κ at g4
  -- `a0 mod t`
  obtain ⟨s5, r5, g5⟩ := g4.block hC 2 []
    ((35, a0) :: (102, κ) :: (103, a0 * pT) :: (104, hi64 a0 pT) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl (by live)
  obtain ⟨s6, r6, g6⟩ := g5.rem hC 103 104 19 20 34 105 false false rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_word] at g6
  generalize ha : remWord64 pT sT dT vT a0 = a at g6
  -- `k mod t`
  obtain ⟨s7, r7, g7⟩ := g6.block hC 2 []
    ((35, a0) :: (102, κ) :: (131, a) :: (132, κ * pT) :: (133, hi64 κ pT) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl (by live)
  obtain ⟨s8, r8, g8⟩ := g7.rem hC 132 133 19 20 34 134 true false rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_word] at g8
  generalize hb : remWord64 pT sT dT vT κ = b at g8
  -- `q0 * k mod t`
  obtain ⟨s9, r9, g9⟩ := g8.block hC 6 []
    ((35, a0) :: (102, κ) :: (131, a) :: (163, b * q0T * pT) ::
      (166, hi64 (b * q0T) pT + hi64 q0T b * pT) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl (by live)
  obtain ⟨s10, r10, g10⟩ := g9.rem hC 163 166 19 20 34 167 true true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul'] at g10
  generalize hc : mulRemWord64 pT sT dT vT b q0T = c at g10
  -- `w mod t`
  obtain ⟨s11, r11, g11⟩ := g10.block hC 4 []
    ((197, (c + a) - (if (c + a).toNat < t.toNat then 0 else t)) :: (35, a0) :: (102, κ) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl
    ⟨congrArg (fun x => some (c + a - x)) (ite_ne_zero_selp ((c + a).toNat < t.toNat) 0 t), by live⟩
  generalize hw : (c + a) - (if (c + a).toNat < t.toNat then 0 else t) = w at g11
  -- sign test
  obtain ⟨s12, r12, g12⟩ := g11.block hC 6 []
    ((203, if (decide (κ.toNat < h1.toNat) || (decide (κ = h1) && decide ((a0 + a0).toNat < q0.toNat))) = true
        then 1 else 0) :: (197, w) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl
    ⟨by
      have h2 := sign_flag (κ.toNat < h1.toNat) (κ = h1) ((a0 + a0).toNat < q0.toNat)
      rw [← shl64_one] at h2 ⊢
      exact congrArg some h2, by live⟩
  obtain ⟨s13, r13, g13⟩ := g12.block hC 5 []
    ((208, if (decide (κ.toNat < h1.toNat) || (decide (κ = h1) && decide ((a0 + a0).toNat < q0.toNat))) = true
        then w else (w - qT) + (if w.toNat < qT.toNat then t else 0)) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl
    ⟨by
      have h2 := ite_ne_zero_selp (w.toNat < qT.toNat) t 0
      have h3 := ite_ne_zero_selp ((decide (κ.toNat < h1.toNat) ||
        (decide (κ = h1) && decide ((a0 + a0).toNat < q0.toNat))) = true) w
        ((w - qT) + (if w.toNat < qT.toNat then t else 0))
      rw [← h3, ← h2]; rfl, by live⟩
  generalize hz : (if (decide (κ.toNat < h1.toNat) || (decide (κ = h1) && decide ((a0 + a0).toNat < q0.toNat))) = true
    then w else (w - qT) + (if w.toNat < qT.toNat then t else 0)) = z at g13
  -- `* scale mod t`
  obtain ⟨s14, r14, g14⟩ := g13.block hC 6 []
    ((211, z * sc * pT) :: (214, hi64 (z * sc) pT + hi64 z sc * pT) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA k) rfl (by live)
  obtain ⟨s15, r15, g15⟩ := g14.rem hC 211 214 19 20 34 215 true true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul] at g15
  have hW : mulRemWord64 pT sT dT vT z sc =
      rawDecode2Word q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT a0 a1 := by
    subst hz hw hc hb ha hκ hr; rfl
  rw [hW] at g15
  obtain ⟨sA, rA, hA⟩ := g15.store hC k rfl rfl rfl hwr
  obtain ⟨sB, rB, hB⟩ := hA.block hC 5 [] ((242, if k + 1 < N then 1 else 0) :: d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT i0 i1 oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN), rfl, rfl, congrArg some (idx_step k),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (ptr_step oA k),
      congrArg some (ptr_step i1 k), congrArg some (ptr_step i0 k), rfl, rfl, trivial⟩
  obtain ⟨sD, rD, hD⟩ := hB.latch (WL := WL) hC (t := 36) rfl rfl
  exact ⟨sD, r1.andThen (r2.andThen (r3.andThen (r4.andThen (r5.andThen (r6.andThen (r7.andThen
    (r8.andThen (r9.andThen (r10.andThen (r11.andThen (r12.andThen (r13.andThen (r14.andThen (r15.andThen
    ((rA.andThen' rB).andThen' rD))))))))))))))), hD.tail rfl⟩

theorem rnsDecode2Limb_ptx_terminates (p : RnsDecode2Param) (hfits : rnsDecode2LimbFits p)
    (inViews : Fin 2 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) (hsz1 : (inViews ⟨1, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsDecode2Limb_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.q0, UInt64.ofNat p.q1, UInt64.ofNat p.t,
       UInt64.ofNat p.scale, UInt64.ofNat (Nat.gcdA p.q0 p.q1 % (p.q1 : ℤ) |>.toNat),
       UInt64.ofNat (p.q0 % p.t), UInt64.ofNat ((p.q0 * p.q1) % p.t), UInt64.ofNat (p.q1 / 2),
       (modNormParams p.q1).pow2s, (modNormParams p.q1).s, (modNormParams p.q1).d, (modNormParams p.q1).v,
       (modNormParams p.t).pow2s, (modNormParams p.t).s, (modNormParams p.t).d, (modNormParams p.t).v]
      2 1 inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawDecode2Out p (inViews ⟨0, by decide⟩) (inViews ⟨1, by decide⟩)) := by
  obtain ⟨hN1, hNle, -⟩ := hfits
  have hN32 : p.N < 2 ^ 32 := by omega
  refine terminates_of_reach decode2_ok (N := p.N) _ inViews (Fin.forall_fin_two.mpr ⟨hsz0, hsz1⟩)
    (fun k => rawDecode2Word (UInt64.ofNat p.q0) (UInt64.ofNat p.q1) (UInt64.ofNat p.t)
      (UInt64.ofNat p.scale) (UInt64.ofNat (Nat.gcdA p.q0 p.q1 % (p.q1 : ℤ) |>.toNat))
      (UInt64.ofNat (p.q0 % p.t)) (UInt64.ofNat ((p.q0 * p.q1) % p.t)) (UInt64.ofNat (p.q1 / 2))
      (modNormParams p.q1).pow2s (modNormParams p.q1).s (modNormParams p.q1).d (modNormParams p.q1).v
      (modNormParams p.t).pow2s (modNormParams p.t).s (modNormParams p.t).d (modNormParams p.t).v
      (wordAt (inViews ⟨0, by decide⟩) k) (wordAt (inViews ⟨1, by decide⟩) k)) _
    (rawDecode2Out_size _ _ _) (fun o ho => by simp only [rawDecode2Out, ofWords, Array.getElem_ofFn]; rfl) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  generalize (modNormParams p.q1).pow2s = p1 at *
  generalize (modNormParams p.q1).s = s1 at *
  generalize (modNormParams p.q1).d = d1 at *
  generalize (modNormParams p.q1).v = v1 at *
  generalize (modNormParams p.t).pow2s = pT at *
  generalize (modNormParams p.t).s = sT at *
  generalize (modNormParams p.t).d = dT at *
  generalize (modNormParams p.t).v = vT at *
  generalize UInt64.ofNat (Nat.gcdA p.q0 p.q1 % (p.q1 : ℤ) |>.toNat) = qi at *
  generalize UInt64.ofNat (p.q0 % p.t) = q0T at *
  generalize UInt64.ofNat ((p.q0 * p.q1) % p.t) = qT at *
  generalize UInt64.ofNat (p.q1 / 2) = h1 at *
  generalize UInt64.ofNat p.q0 = q0 at *
  generalize UInt64.ofNat p.q1 = q1 at *
  generalize UInt64.ofNat p.scale = sc at *
  generalize UInt64.ofNat p.t = t at *
  generalize p.N = N at *
  obtain ⟨s1', r1, g1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN1 hN32), by live⟩
  obtain ⟨s2, r2, g2⟩ := g1.fall (WL := WL) X.code (t := 250) rfl rfl
  obtain ⟨s3, r3, g3⟩ := g2.block X.code 29
    [q0, q1, t, sc, qi, q0T, qT, h1, p1, d1, v1, pT, dT, vT, inA ⟨0, by decide⟩, inA ⟨1, by decide⟩, outA, s1, sT]
    (d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA 0) rfl
    ⟨X.prm 1 (by simp), X.prm 2 (by simp), X.prm 3 (by simp), X.prm 4 (by simp), X.prm 5 (by simp),
      X.prm 6 (by simp), X.prm 7 (by simp), X.prm 8 (by simp), X.prm 9 (by simp), X.prm 11 (by simp),
      X.prm 12 (by simp), X.prm 13 (by simp), X.prm 15 (by simp), X.prm 16 (by simp),
      X.inD ⟨0, by decide⟩, X.inD ⟨1, by decide⟩, X.outD, X.prm 10 (by simp), X.prm 14 (by simp),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [look], by simp [look], by simp [look],
      congrArg some (low32_and63 s1), congrArg some (low32_and63 sT), trivial⟩
  obtain ⟨s4, r4, g4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 36 else 250)
      (d2Inv N q0 q1 t sc qi q0T qT h1 p1 s1 d1 v1 pT sT dT vT (inA ⟨0, by decide⟩) (inA ⟨1, by decide⟩) outA k)) _
    (fun k hk st hst => d2_step hN32 hk X.code (X.rd ⟨0, by decide⟩ k hk) (X.rd ⟨1, by decide⟩ k hk)
      (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < N by omega)]; exact g3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at g4
  exact ⟨s4, 250, _, r1.andThen (r2.andThen (r3.andThen r4)), g4, rfl⟩

end SigabaNeo.Lattices.GPU
