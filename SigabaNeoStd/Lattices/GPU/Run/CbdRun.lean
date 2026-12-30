import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Cbd
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Kernel facts -/

private theorem cbd_ok : KernelOk rnsCbdSample_prog.decoded rnsCbdSample_kernel.body
    "bgv_rns_cbd_sample_param_0" "bgv_rns_cbd_sample_param_1" "bgv_rns_cbd_sample_param_2" "bgv_rns_cbd_sample_param_3" "bgv_rns_cbd_sample_param_4" "bgv_rns_cbd_sample_param_5" := by
  check_abi rnsCbdSample_prog rnsCbdSample_kernel

/-! ## 2. Symbolic run -/

/-- Registers live at the head of output iteration `k`. -/
private def cbdOuter (N : ℕ) (q : UInt64) (eta hb : ℕ) (oA cA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat eta), (5, UInt64.ofNat hb), (8, oA), (9, UInt64.ofNat N), (12, q), (13, 0), (14, cA),
   (15, UInt64.ofNat (2 * hb)), (16, UInt64.ofNat k)]

/-- Registers live at the head of bit `j`: both partial bit sums. -/
private def cbdInner (N : ℕ) (q : UInt64) (eta hb : ℕ) (oA cA : UInt64) (r : ByteArray) (k j : ℕ) : SymRegs :=
  (17, UInt64.ofNat (2 * k * hb)) :: (18, UInt64.ofNat j) ::
    (19, UInt64.ofNat (cbdBitSum r (2 * k * hb + hb) j)) :: (20, UInt64.ofNat (cbdBitSum r (2 * k * hb) j)) ::
    cbdOuter N q eta hb oA cA k

private theorem shr3 {j : ℕ} (h : j < 2 ^ 32) : shrw 64 (UInt64.ofNat j) (UInt64.ofNat 3) = UInt64.ofNat (j / 8) := by
  apply UInt64.toNat_inj.mp
  rw [shrw_toNat, show Nat.min ((UInt64.ofNat 3).toNat % 2 ^ 32) 64 = 3 by decide,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

/-- Bit `j % 8` of a coin byte, as the kernel extracts it. -/
private theorem bit_val (b : UInt8) {j : ℕ} (h : j < 2 ^ 32) :
    low32 (low32 (shrw 32 (UInt64.ofNat b.toNat) (low32 (low32 (UInt64.ofNat j) &&& UInt64.ofNat 7)) &&&
      UInt64.ofNat 1)) = UInt64.ofNat ((b.toNat >>> (j % 8)) &&& 1) := by
  have hb := b.toNat_lt
  have e1 : (low32 (low32 (UInt64.ofNat j) &&& UInt64.ofNat 7)).toNat = j % 8 := by
    rw [low32_toNat, UInt64.toNat_and, low32_toNat, UInt64.toNat_ofNat',
      show (UInt64.ofNat 7).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hmin : Nat.min (j % 8 % 2 ^ 32) 32 = j % 8 := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left (by omega)
  have hlt : (b.toNat >>> (j % 8)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat_inj.mp
  rw [low32_toNat, low32_toNat, UInt64.toNat_and, shrw_toNat, e1, hmin,
    show (UInt64.ofNat 1).toNat = 1 by decide, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show b.toNat % 2 ^ 64 % 2 ^ 32 = b.toNat by omega]
  omega

private theorem cbd_inner_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} {q oA cA : UInt64} {eta hb k j : ℕ} (heta : eta ≤ 256) (hj : j < eta)
    (r : ByteArray) (hC : (P.env default).code = rnsCbdSample_kernel.body)
    (hrd : ∀ i < 2 * hb, RdB P WL (cA + UInt64.ofNat (2 * k * hb + i))
      (UInt64.ofNat (r.data.getD (2 * k * hb + i) 0).toNat)) (hhb : eta ≤ 8 * hb)
    {st : TState Reg} (h : Abs st 23 (cbdInner N q eta hb oA cA r k j)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (if j + 1 < eta then 23 else 42) (cbdInner N q eta hb oA cA r k (j + 1)) := by
  have hrd1 := hrd (j / 8) (by omega)
  have hrd2 := hrd (hb + j / 8) (by omega)
  have a1 : cA + UInt64.ofNat (2 * k * hb + j / 8) =
      cA + (shrw 64 (UInt64.ofNat j) (UInt64.ofNat 3) + UInt64.ofNat (2 * k * hb)) := by
    rw [shr3 (by omega), ← UInt64.ofNat_add, Nat.add_comm]
  have a2 : cA + UInt64.ofNat (2 * k * hb + (hb + j / 8)) =
      cA + (shrw 64 (UInt64.ofNat j) (UInt64.ofNat 3) + UInt64.ofNat (2 * k * hb)) + UInt64.ofNat hb := by
    rw [← a1, UInt64.add_assoc, ← UInt64.ofNat_add]
    congr 2; omega
  rw [a1] at hrd1
  rw [a2, ← Nat.add_assoc] at hrd2
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) hC 18 [_, _]
    ((35, if j + 1 < eta then 1 else 0) :: cbdInner N q eta hb oA cA r k (j + 1)) rfl
    ⟨hrd1, hrd2, congrArg some (latch_flag hj (by omega)), rfl, congrArg some (idx_step j),
      by
        rw [cbdBitSum_succ, UInt64.ofNat_add, ← bit_val _ (show j < 2 ^ 32 by omega)]; rfl,
      by
        rw [cbdBitSum_succ, UInt64.ofNat_add, ← bit_val _ (show j < 2 ^ 32 by omega)]; rfl,
      by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.latch (WL := WL) hC (t := 23) rfl rfl
  exact ⟨s2, r1.andThen r2, h2.tail rfl⟩

private theorem cbd_diff {q pos neg : ℕ} (hp : pos ≤ 256) (hn : neg ≤ 256) (hq : q < 2 ^ 64) (hnq : neg < q) :
    (UInt64.ofNat pos - UInt64.ofNat neg) +
      (if (UInt64.ofNat pos).toNat < (UInt64.ofNat neg).toNat then UInt64.ofNat q else 0) =
      UInt64.ofNat (if neg ≤ pos then pos - neg else q + pos - neg) := by
  simp only [ofNat_lt_iff (show pos < 2 ^ 64 by omega) (show neg < 2 ^ 64 by omega)]
  by_cases h : neg ≤ pos
  · rw [ite_eq_right (by omega), ite_eq_left h, UInt64.add_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_comm, UInt64.ofNat_add, UInt64.add_sub_cancel]
  · rw [ite_eq_left (by omega), ite_eq_right h]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      UInt64.toNat_ofNat']
    omega

private theorem cbd_outer_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN : N < 2 ^ 32) {oA cA : UInt64} {q eta hb k : ℕ} (heta1 : 1 ≤ eta)
    (heta : eta ≤ 256) (hhb : eta ≤ 8 * hb) (hq : q < 2 ^ 64) (hetaq : eta < q) (hk : k < N)
    (r : ByteArray) (hC : (P.env default).code = rnsCbdSample_kernel.body)
    (hrd : ∀ i < 2 * hb, RdB P WL (cA + UInt64.ofNat (2 * k * hb + i))
      (UInt64.ofNat (r.data.getD (2 * k * hb + i) 0).toNat))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 19 (cbdOuter N (UInt64.ofNat q) eta hb oA cA k)) :
    ∃ st', Reach P WL st st' [(k, rawCbdWord q eta hb r k)] ∧
      Abs st' (if k + 1 < N then 19 else 52) (cbdOuter N (UInt64.ofNat q) eta hb oA cA (k + 1)) := by
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) hC 4 [] (cbdInner N (UInt64.ofNat q) eta hb oA cA r k 0) rfl
    ⟨by
      rw [show 2 * k * hb = k * (2 * hb) by ring, UInt64.ofNat_mul k (2 * hb)]; rfl, by live⟩
  obtain ⟨s2, r2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := eta)
    (fun j st => Abs st (if j < eta then 23 else 42) (cbdInner N (UInt64.ofNat q) eta hb oA cA r k j))
    (fun j hj st hst => cbd_inner_step heta hj r hC hrd hhb (by rwa [ite_eq_left hj] at hst))
    (by rw [ite_eq_left (show 0 < eta by omega)]; exact h1)
  rw [ite_eq_right (Nat.lt_irrefl eta)] at h2
  have hp := cbdBitSum_le r (2 * k * hb) eta
  have hn := cbdBitSum_le r (2 * k * hb + hb) eta
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) hC 6 []
    ((41, oA + UInt64.ofNat (8 * k)) :: (39, rawCbdWord q eta hb r k) ::
      cbdOuter N (UInt64.ofNat q) eta hb oA cA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, by
      unfold rawCbdWord
      dsimp only
      rw [← cbd_diff (hp.trans heta) (hn.trans heta) hq (by omega)]
      exact congrArg (fun c => some (UInt64.ofNat (cbdBitSum r (2 * k * hb) eta) -
        UInt64.ofNat (cbdBitSum r (2 * k * hb + hb) eta) + c)) (ite_ne_zero_selp _ _ _), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, r5, h5⟩ := h4.block (WL := WL) hC 2 []
    ((42, if k + 1 < N then 1 else 0) :: cbdOuter N (UInt64.ofNat q) eta hb oA cA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, r6, h6⟩ := h5.latch (WL := WL) hC (t := 19) rfl rfl
  exact ⟨s6, r1.andThen (r2.andThen (r3.andThen ((r4.andThen' r5).andThen' r6))), h6.tail rfl⟩

theorem rnsCbdSample_ptx_terminates (p : RnsCbdParam) (hfits : rnsCbdSampleFits p)
    (coins : ByteArray) (hCoinSz : coins.size = cbdCoinBytes p.N p.eta) :
    ptxSemantics.Terminates rnsCbdSample_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.q, UInt64.ofNat p.eta, UInt64.ofNat (cbdHalfBytes p.eta)]
      0 1 Fin.elim0 Fin.elim0 coins (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawCbdOut p coins) := by
  obtain ⟨hN1, hNle, hq3, heta1, h2eta, hetale, h2q, hw⟩ := hfits
  rw [hw] at h2q
  have hN32 : p.N < 2 ^ 32 := by omega
  have hhb : p.eta ≤ 8 * cbdHalfBytes p.eta := by unfold cbdHalfBytes; omega
  have hhb' : cbdHalfBytes p.eta ≤ 32 := by unfold cbdHalfBytes; omega
  unfold cbdCoinBytes at hCoinSz
  rw [show (Fin.elim0 : Fin 0 → ℕ) = fun _ => 8 from funext fun i => i.elim0]
  refine terminates_of_reach_coins cbd_ok (N := p.N) _ Fin.elim0 (fun i => i.elim0) coins 0
    (fun k => rawCbdWord p.q p.eta (cbdHalfBytes p.eta) coins k) _
    (ofWords_size _ _) (fun o ho => by simp only [rawCbdOut, ofWords, Array.getElem_ofFn]) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  generalize cbdHalfBytes p.eta = hb at *
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) X.code 11
    [pA, oD, cA, UInt64.ofNat p.eta, UInt64.ofNat hb, outA, UInt64.ofNat p.N]
    [(10, 0), (4, UInt64.ofNat p.eta), (5, UInt64.ofNat hb), (8, outA), (9, UInt64.ofNat p.N), (3, pA), (2, cA)]
    rfl
    ⟨X.p0, X.p2, X.p4, X.prm 2 (by simp), X.prm 3 (by simp), X.outD, X.prm 0 (by simp),
      congrArg some (nz_flag hN1 hN32), by live⟩
  obtain ⟨s2, r2, h2⟩ := h1.fall (WL := WL) X.code (t := 60) rfl rfl
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) X.code 1 []
    [(11, 0), (4, UInt64.ofNat p.eta), (5, UInt64.ofNat hb), (8, outA), (9, UInt64.ofNat p.N), (3, pA), (2, cA)]
    rfl ⟨congrArg some (nz_flag heta1 (by omega)), by live⟩
  obtain ⟨s4, r4, h4⟩ := h3.fall (WL := WL) X.code (t := 53) rfl rfl
  obtain ⟨s5, r5, h5⟩ := h4.block (WL := WL) X.code 5 [UInt64.ofNat p.q]
    (cbdOuter p.N (UInt64.ofNat p.q) p.eta hb outA cA 0) rfl
    ⟨X.prm 1 (by simp), rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      have e : UInt64.ofNat (2 * hb) = shl64 (UInt64.ofNat hb) (UInt64.ofNat 1) := by
        rw [shl64_one, ← UInt64.ofNat_add, Nat.two_mul]
      rw [e]; rfl, rfl, trivial⟩
  obtain ⟨s6, r6, h6⟩ := Reach.loop (P := P) (WL := WL) (n := p.N)
    (fun k st => Abs st (if k < p.N then 19 else 52) (cbdOuter p.N (UInt64.ofNat p.q) p.eta hb outA cA k)) _
    (fun k hk st hst => cbd_outer_step hN32 heta1 hetale hhb (by omega) (by omega) hk coins X.code
      (fun i hi => X.coinB _ (by
        have h1 : (k + 1) * (2 * hb) ≤ p.N * (2 * hb) := Nat.mul_le_mul_right _ hk
        have h2 : (k + 1) * (2 * hb) = 2 * k * hb + 2 * hb := by ring
        omega))
      (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left (show 0 < p.N by omega)]; exact h5)
  rw [ite_eq_right (Nat.lt_irrefl p.N)] at h6
  obtain ⟨s7, r7, h7⟩ := h6.jump (WL := WL) X.code (t := 60) rfl
  exact ⟨s7, 60, _, r1.andThen (r2.andThen (r3.andThen (r4.andThen (r5.andThen (r6.andThen' r7))))), h7,
    Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU
