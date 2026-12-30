import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Switch
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the `modulusSwitch` kernel. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk modulusSwitch_prog.decoded modulusSwitch_kernel.body
    "tfhe_modulus_switch_param_0" "tfhe_modulus_switch_param_1" "tfhe_modulus_switch_param_2"
    "tfhe_modulus_switch_param_3" "tfhe_modulus_switch_param_4" "tfhe_modulus_switch_param_5" := by
  check_abi modulusSwitch_prog modulusSwitch_kernel

/-- Registers live at the head of iteration `k`. -/
private def switchInv (N : ℕ) (aA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (8, UInt64.ofNat k),
   (11, oA + UInt64.ofNat (8 * k)), (12, aA + UInt64.ofNat (8 * k))]

/-- One output word. -/
def switchWord (a : UInt64) : UInt64 :=
  shrw 64 (shl64 a (UInt64.ofNat 11) + UInt64.ofNat 2147483648) (UInt64.ofNat 32)

private theorem switch_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN' : N < 2 ^ 32) {aA oA a : UInt64} {k : ℕ}
    (hk : k < N) (hC : (P.env default).code = modulusSwitch_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * k)) a)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 14 (switchInv N aA oA k)) :
    ∃ st', Reach P WL st st' [(k, switchWord a)] ∧
      Abs st' (if k + 1 < N then 14 else 24) (switchInv N aA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 4 [a]
    ((16, switchWord a) :: switchInv N aA oA k) rfl ⟨ha, by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 4 []
    ((17, if k + 1 < N then 1 else 0) :: switchInv N aA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, congrArg some (idx_step k),
      congrArg some (ptr_step oA k), congrArg some (ptr_step aA k), trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch hC (t := 14) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

theorem switch_terminates {N : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32)
    (inViews : Fin 1 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * N) :
    ptxSemantics.Terminates modulusSwitch_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N] 1 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => switchWord (wordAt (inViews 0) k)) := by
  refine terminates_of_reach kernel_ok (N := N) _ inViews hsz
    (fun k => switchWord (wordAt (inViews 0) k)) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 24) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 7 [inA 0, outA]
    (switchInv N (inA 0) outA 0) rfl
    ⟨X.inD 0, X.outD, rfl, rfl, by simp [look], by simp [look], trivial⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 14 else 24) (switchInv N (inA 0) outA k)) _
    (fun k hk st hst => switch_step hN' hk X.code (X.rd 0 k hk) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 24, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, rfl⟩

end SigabaNeo.Lattices.GPU
