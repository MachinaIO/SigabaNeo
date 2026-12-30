import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Scale
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

private theorem scale_ok : KernelOk rnsScale_prog.decoded rnsScale_kernel.body
    "bgv_rns_scale_param_0" "bgv_rns_scale_param_1" "bgv_rns_scale_param_2"
    "bgv_rns_scale_param_3" "bgv_rns_scale_param_4" "bgv_rns_scale_param_5" := by
  check_abi rnsScale_prog rnsScale_kernel

/-! ## 2. Symbolic run -/

/-- Registers live at the head of iteration `k`. -/
private def scaleInv (N : ℕ) (c pow2s s d v iA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (6, c), (7, UInt64.ofNat k), (8, pow2s), (9, d), (10, v),
   (17, oA + UInt64.ofNat (8 * k)), (18, iA + UInt64.ofNat (8 * k)), (19, s &&& 63)]

private theorem scale_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32) {c pow2s s d v iA oA a : UInt64} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = rnsScale_kernel.body)
    (hrd : RdG P WL (iA + UInt64.ofNat (8 * k)) a) (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 21 (scaleInv N c pow2s s d v iA oA k)) :
    ∃ st', Reach P WL st st' [(k, mulRemWord64 pow2s s d v a c)] ∧
      Abs st' (if k + 1 < N then 21 else 61) (scaleInv N c pow2s s d v iA oA (k + 1)) := by
  obtain ⟨s1, r1, h1⟩ := h.block hC 7 [a]
    ((23, a * c * pow2s) :: (26, hi64 (a * c) pow2s + hi64 a c * pow2s) ::
      scaleInv N c pow2s s d v iA oA k) rfl
    (And.intro hrd (by live))
  obtain ⟨s2, r2, h2⟩ := h1.rem hC 23 26 9 10 19 27 false true rfl rfl rfl rfl rfl rfl rfl rfl
  rw [rem_mul] at h2
  obtain ⟨s3, r3, h3⟩ := h2.store hC k rfl rfl rfl hwr
  obtain ⟨s4, r4, h4⟩ := h3.block hC 4 []
    ((54, if k + 1 < N then 1 else 0) :: scaleInv N c pow2s s d v iA oA (k + 1)) rfl (by
      refine ⟨?_, rfl, rfl, congrArg some (idx_step k), rfl, rfl, rfl,
        congrArg some (ptr_step oA k), congrArg some (ptr_step iA k), rfl, trivial⟩
      change some (if (UInt64.ofNat k + UInt64.ofNat 1).toNat < (UInt64.ofNat N).toNat then (1 : UInt64) else 0) = _
      rw [idx_step]
      simp only [ofNat_lt_iff (show k + 1 < 2 ^ 64 by omega) (show N < 2 ^ 64 by omega)])
  obtain ⟨s5, r5, h5⟩ := h4.latch hC (t := 21) rfl rfl
  exact ⟨s5, r1.andThen (r2.andThen ((r3.andThen' r4).andThen' r5)), h5.sub fun r x hx => by
    unfold look
    cases hb : Nat.beq 54 r
    · exact hx
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases hx⟩

theorem rnsScale_ptx_terminates (p : RnsLimbParam) (hfits : rnsLimbFits p) (c : UInt64)
    (inViews : Fin 1 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsScale_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.q, c,
       (modNormParams p.q).pow2s, (modNormParams p.q).s, (modNormParams p.q).d, (modNormParams p.q).v]
      1 1 inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawScaleOut p.N c (modNormParams p.q).pow2s
        (modNormParams p.q).s (modNormParams p.q).d (modNormParams p.q).v (inViews ⟨0, by decide⟩)) := by
  obtain ⟨hN1, hNle, -⟩ := hfits
  generalize (modNormParams p.q).pow2s = pow2s
  generalize (modNormParams p.q).s = s
  generalize (modNormParams p.q).d = d
  generalize (modNormParams p.q).v = v
  generalize UInt64.ofNat p.q = q
  generalize p.N = N at *
  have hN32 : N < 2 ^ 32 := by omega
  refine terminates_of_reach scale_ok (N := N) _ inViews (fun i => by
      obtain rfl : i = ⟨0, by decide⟩ := by omega
      exact hsz0)
    (fun k => mulRemWord64 pow2s s d v (wordAt (inViews ⟨0, by decide⟩) k) c) _
    (rawScaleOut_size _ _ _ _ _ _ _) (fun o ho => by simp only [rawScaleOut, ofWords, Array.getElem_ofFn]; rfl) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  have hz : (if UInt64.ofNat N = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0 := by
    refine ite_eq_right fun h0 => ?_
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨s1, r1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some hz, by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.fall X.code (t := 61) rfl rfl
  obtain ⟨s3, r3, h3⟩ := h2.block X.code 14 [c, pow2s, d, v, inA ⟨0, by decide⟩, outA, s]
    (scaleInv N c pow2s s d v (inA ⟨0, by decide⟩) outA 0) rfl
    ⟨X.prm 2 (by simp), X.prm 3 (by simp), X.prm 5 (by simp), X.prm 6 (by simp), X.inD ⟨0, by decide⟩, X.outD,
      X.prm 4 (by simp), rfl, rfl, rfl, rfl, rfl, rfl, by simp [look], by simp [look],
      congrArg some (low32_and63 s), trivial⟩
  obtain ⟨s4, r4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 21 else 61)
      (scaleInv N c pow2s s d v (inA ⟨0, by decide⟩) outA k)) _
    (fun k hk st hst => scale_step hN32 hk X.code (X.rd ⟨0, by decide⟩ k hk) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < N by omega)]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 61, _, r1.andThen (r2.andThen (r3.andThen r4)), h4, rfl⟩

end SigabaNeo.Lattices.GPU
