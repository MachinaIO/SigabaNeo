import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Noise
import SigabaNeoStd.Lattices.GPU.Run.Coin

/-! Execution of the `gaussianSample` kernel: one difference of two bit sums per output word. -/
namespace SigabaNeo.Lattices.GPU

/-- Sample `k`: the difference of the two bit sums, reduced modulo `q`. -/
def noiseVal (q : ℕ) (r : ByteArray) (k : ℕ) : ℕ :=
  let s := 129 + coinSum r (k * 258) 129 - coinSum r (k * 258 + 129) 129
  if s < 129 then s + q - 129 else s - 129

theorem noiseVal_lt {q : ℕ} (hq : 129 < q) (r : ByteArray) (k : ℕ) : noiseVal q r k < q := by
  have h1 := coinSum_le r (k * 258) 129
  have h2 := coinSum_le r (k * 258 + 129) 129
  unfold noiseVal
  dsimp only
  split_ifs <;> omega

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk gaussianSample_prog.decoded gaussianSample_kernel.body
    "tfhe_gaussian_sample_param_0" "tfhe_gaussian_sample_param_1" "tfhe_gaussian_sample_param_2"
    "tfhe_gaussian_sample_param_3" "tfhe_gaussian_sample_param_4" "tfhe_gaussian_sample_param_5" := by
  check_abi gaussianSample_prog gaussianSample_kernel

/-- The partial sum after `i` pairs of bits. -/
private def partSum (r : ByteArray) (b i : ℕ) : ℕ := 129 + coinSum r b i - coinSum r (b + 129) i

private def nsOuter (N : ℕ) (q cA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (6, cA), (7, q), (11, oA), (8, UInt64.ofNat k)]

private def nsInner (N : ℕ) (q cA oA : UInt64) (r : ByteArray) (k i : ℕ) : SymRegs :=
  (12, UInt64.ofNat (k * 258 + i)) :: (13, UInt64.ofNat (129 - i)) :: (14, UInt64.ofNat (partSum r (k * 258) i)) ::
    nsOuter N q cA oA k

/-- Bit `j` of the coins, as the kernel extracts it. -/
private theorem bit_val (r : ByteArray) (j : ℕ) :
    shrw 64 (UInt64.ofNat (r.data.getD (j / 8) 0).toNat) (low32 (low32 (UInt64.ofNat j) &&& UInt64.ofNat 7)) &&&
      UInt64.ofNat 1 = UInt64.ofNat (coinBit r j) := by
  have hb := (r.data.getD (j / 8) 0).toNat_lt
  have e1 : (low32 (low32 (UInt64.ofNat j) &&& UInt64.ofNat 7)).toNat = j % 8 := by
    rw [low32_toNat, UInt64.toNat_and, low32_toNat, UInt64.toNat_ofNat',
      show (UInt64.ofNat 7).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hmin : Nat.min (j % 8 % 2 ^ 32) 64 = j % 8 := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left (by omega)
  unfold coinBit
  generalize (r.data.getD (j / 8) 0).toNat = b at *
  have hlt : b >>> (j % 8) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, shrw_toNat, e1, hmin, show (UInt64.ofNat 1).toNat = 1 by decide,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', show b % 2 ^ 64 % 2 ^ 64 = b by omega]
  omega

private theorem part_step (r : ByteArray) {b i : ℕ} (hi : i < 129) :
    UInt64.ofNat (coinBit r (b + i)) + UInt64.ofNat (partSum r b i) - UInt64.ofNat (coinBit r (b + i + 129)) =
      UInt64.ofNat (partSum r b (i + 1)) := by
  have h1 := coinSum_le r (b + 129) i
  have h2 : coinBit r (b + i + 129) ≤ 1 := by unfold coinBit; exact Nat.and_le_right
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_sub (by unfold partSum; omega)]
  refine congrArg UInt64.ofNat ?_
  unfold partSum
  rw [coinSum, coinSum, show b + 129 + i = b + i + 129 by omega]
  omega

private theorem part_val (r : ByteArray) {b i : ℕ} (hi : i < 129) :
    (shrw 64 (UInt64.ofNat (r.data.getD ((b + i) / 8) 0).toNat)
          (low32 (low32 (UInt64.ofNat (b + i)) &&& UInt64.ofNat 7)) &&& UInt64.ofNat 1) + UInt64.ofNat (partSum r b i) -
        (shrw 64 (UInt64.ofNat (r.data.getD ((b + i + 129) / 8) 0).toNat)
          (low32 (low32 (UInt64.ofNat (b + i) + UInt64.ofNat 129) &&& UInt64.ofNat 7)) &&& UInt64.ofNat 1) =
      UInt64.ofNat (partSum r b (i + 1)) := by
  rw [← UInt64.ofNat_add (b + i) 129, bit_val, bit_val, part_step r hi]

private theorem down_step {i : ℕ} (hi : i < 129) :
    UInt64.ofNat (129 - i) + UInt64.ofNat 18446744073709551615 = UInt64.ofNat (129 - (i + 1)) := by
  rw [← UInt64.ofNat_add]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

private theorem down_flag {i : ℕ} (hi : i < 129) :
    (if UInt64.ofNat (129 - i) + UInt64.ofNat 18446744073709551615 = UInt64.ofNat 0 then (0 : UInt64) else 1) =
      if i + 1 < 129 then 1 else 0 := by
  rw [down_step hi]
  have h : (UInt64.ofNat (129 - (i + 1)) = UInt64.ofNat 0) ↔ ¬i + 1 < 129 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  simp only [h, ite_not]

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop}
  {N : ℕ} {cA oA : UInt64}

private theorem ns_inner_step {q : UInt64} {r : ByteArray} {k i : ℕ} (hk : k < 2 ^ 32) (hi : i < 129)
    (hC : (P.env default).code = gaussianSample_kernel.body)
    (h1 : RdB P WL (cA + UInt64.ofNat ((k * 258 + i) / 8)) (UInt64.ofNat (r.data.getD ((k * 258 + i) / 8) 0).toNat))
    (h2 : RdB P WL (cA + UInt64.ofNat ((k * 258 + i + 129) / 8))
      (UInt64.ofNat (r.data.getD ((k * 258 + i + 129) / 8) 0).toNat))
    {st : TState Reg} (h : Abs st 16 (nsInner N q cA oA r k i)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (if i + 1 < 129 then 16 else 37) (nsInner N q cA oA r k (i + 1)) := by
  have e1 : shrw 64 (UInt64.ofNat (k * 258 + i)) (UInt64.ofNat 3) = UInt64.ofNat ((k * 258 + i) / 8) :=
    shr_ofNat (by omega) (by decide)
  have e2 : shrw 64 (UInt64.ofNat (k * 258 + i) + UInt64.ofNat 129) (UInt64.ofNat 3) =
      UInt64.ofNat ((k * 258 + i + 129) / 8) := by
    rw [← UInt64.ofNat_add]; exact shr_ofNat (by omega) (by decide)
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨s1, q1, g1⟩ := h.block (WL := WL) hC 20 [_, _]
    ((31, if i + 1 < 129 then 1 else 0) :: nsInner N q cA oA r k (i + 1)) rfl
    ⟨h1, h2, congrArg some (down_flag hi), by
        rw [← Nat.add_assoc]
        exact congrArg some (idx_step (k * 258 + i)), congrArg some (down_step hi), congrArg some (part_val r hi), by live⟩
  obtain ⟨s2, q2, g2⟩ := g1.latch (WL := WL) hC (t := 16) rfl rfl
  exact ⟨s2, q1.andThen q2, g2.tail rfl⟩

private theorem final_val {q s : ℕ} (hq : 129 < q) (hq' : q ≤ 2 ^ 33) (hs : s ≤ 258) :
    UInt64.ofNat s + (if (if (UInt64.ofNat s).toNat < (UInt64.ofNat 129).toNat then (1 : UInt64) else 0) = 0 then UInt64.ofNat 0
      else UInt64.ofNat q) + UInt64.ofNat 18446744073709551487 =
      UInt64.ofNat (if s < 129 then s + q - 129 else s - 129) := by
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), show 129 % 2 ^ 64 = 129 from rfl]
  apply UInt64.toNat_inj.mp
  by_cases h : s < 129
  · simp only [h, ite_true]
    rw [ite_eq_right (by decide), ← UInt64.ofNat_add, ← UInt64.ofNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  · simp only [h, ite_false, ite_true]
    rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega

set_option maxRecDepth 4000 in
private theorem ns_outer_step (hN' : N < 2 ^ 32) {q : ℕ} (hq : 129 < q) (hq' : q ≤ 2 ^ 33) {r : ByteArray} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = gaussianSample_kernel.body)
    (hr : ∀ j < k * 258 + 258, RdB P WL (cA + UInt64.ofNat (j / 8)) (UInt64.ofNat (r.data.getD (j / 8) 0).toNat))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 13 (nsOuter N (UInt64.ofNat q) cA oA k)) :
    ∃ st', Reach P WL st st' [(k, UInt64.ofNat (noiseVal q r k))] ∧
      Abs st' (if k + 1 < N then 13 else 47) (nsOuter N (UInt64.ofNat q) cA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block (WL := WL) hC 3 [] (nsInner N (UInt64.ofNat q) cA oA r k 0) rfl
    ⟨congrArg some (UInt64.ofNat_mul k 258).symm, by live⟩
  obtain ⟨s2, q2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := 129)
    (fun i st => Abs st (if i < 129 then 16 else 37) (nsInner N (UInt64.ofNat q) cA oA r k i))
    (fun i hi st hst => ns_inner_step (hk.trans hN') hi hC (hr _ (by omega)) (hr _ (by omega))
      (by rwa [ite_eq_left hi] at hst)) h1
  have hs : partSum r (k * 258) 129 ≤ 258 := by
    have := coinSum_le r (k * 258) 129
    unfold partSum
    omega
  obtain ⟨s3, q3, h3⟩ := h2.block (WL := WL) hC 6 []
    ((37, oA + UInt64.ofNat (8 * k)) :: (35, UInt64.ofNat (noiseVal q r k)) :: nsOuter N (UInt64.ofNat q) cA oA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, congrArg some (final_val hq hq' hs), by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, q5, h5⟩ := h4.block (WL := WL) hC 2 []
    ((38, if k + 1 < N then 1 else 0) :: nsOuter N (UInt64.ofNat q) cA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, rfl, rfl, rfl, congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, q6, h6⟩ := h5.latch (WL := WL) hC (t := 13) rfl rfl
  exact ⟨s6, q1.andThen (q2.andThen (q3.andThen ((q4.andThen' q5).andThen' q6))), h6.tail rfl⟩

theorem noise_terminates {N q : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (hq : 129 < q) (hq' : q ≤ 2 ^ 33) (coins : ByteArray)
    (hc : coins.size = (N * 258 + 7) / 8) :
    ptxSemantics.Terminates gaussianSample_prog (some singleThreadPtxConfig) [UInt64.ofNat N, UInt64.ofNat q] 0 1
      Fin.elim0 Fin.elim0 coins (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => UInt64.ofNat (noiseVal q coins k)) := by
  rw [show (Fin.elim0 : Fin 0 → ℕ) = fun _ => 8 from funext fun i => i.elim0]
  refine terminates_of_reach_coins kernel_ok (N := N) _ Fin.elim0 (fun i => i.elim0) coins 0
    (fun k => UInt64.ofNat (noiseVal q coins k)) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block (WL := WL) X.code 6 [pA, oD, cA, UInt64.ofNat N]
    [(5, 0), (3, pA), (4, UInt64.ofNat N), (1, oD), (2, cA)] rfl
    ⟨X.p0, X.p2, X.p4, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall (WL := WL) X.code (t := 47) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block (WL := WL) X.code 6 [UInt64.ofNat q, outA]
    (nsOuter N (UInt64.ofNat q) cA outA 0) rfl ⟨X.prm 1 (by simp), X.outD, by live⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 13 else 47) (nsOuter N (UInt64.ofNat q) cA outA k)) _
    (fun k hk st hst => ns_outer_step hN' hq hq' hk X.code (fun j hj => X.coinB _ (by omega)) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 47, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU
