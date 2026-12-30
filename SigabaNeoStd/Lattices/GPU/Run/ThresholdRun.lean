import SigabaNeoStd.Lattices.GPU.Run.Bytes
import SigabaNeoStd.Lattices.GPU.Decode.Threshold

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem thresholdOk : KernelOk threshold_prog.decoded threshold_kernel.body
    "tfhe_threshold_param_0" "tfhe_threshold_param_1" "tfhe_threshold_param_2"
    "tfhe_threshold_param_3" "tfhe_threshold_param_4" "tfhe_threshold_param_5" := by
  check_abi threshold_prog threshold_kernel

/-- The original decoder uses byte 2 as padding. The first byte is the
most significant bit. The result also covers all other byte patterns. -/
def thresholdByte (a b : UInt8) : UInt8 := if b = 2 ∨ a = 0 then 1 else 0

private theorem cmp (a b : UInt8) :
    (AluOp.setp .eq 16 true).apply [(byteWord a).toNat,(byteWord b).toNat] =
      (if a = b then (1:UInt64) else 0).toNat := by
  rw [byteWord_nat, byteWord_nat]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  unfold AluOp.apply Cmp.on Cmp.test toInt
  simp only [↓reduceIte, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 16), beq_iff_eq]
  simp only [← UInt8.toNat_inj]
  split_ifs <;> simp only [UInt64.toNat_ofNat] <;> omega

private theorem prev (i : UInt64) (n : ℕ) (hn : 0 < n) :
    i + UInt64.ofNat n - 1 = i + UInt64.ofNat (n-1) := by
  rw [UInt64.ofNat_sub hn, UInt64.sub_eq_add_neg, UInt64.add_assoc,
    UInt64.sub_eq_add_neg]
  rfl

theorem threshold_terminates (params : List UInt64) (b : ByteArray) (hn : 0 < b.size) :
    ptxSemantics.Terminates threshold_prog (some singleThreadPtxConfig) params 1 1 (fun _ => b)
      (fun _ => 8) ByteArray.empty (fun _ => 1) (fun _ => 8) 0 [] 0
      (fun _ => oneByte (thresholdByte (byteAt b 0) (byteAt b (b.size-1)))) := by
  let a := byteAt b 0
  let y := byteAt b (b.size-1)
  refine terminates_of_bytes thresholdOk (N := 0) (size := 1) (by decide)
    params (fun _ => 0) (fun _ => b) (fun _ => Nat.zero_le _) ByteArray.empty 0 true
    (fun _ => thresholdByte a y) _ rfl (oneByte_eq _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X B st h
  have ha : RdB P WL (inA 0) (byteWord a) := by simpa [a, byteAt] using B.byte 0 0 hn
  have hy : RdB P WL (inA 0 + UInt64.ofNat b.size - 1) (byteWord y) := by
    rw [prev _ _ hn]
    exact B.byte 0 _ (by omega)
  have hw : WritableSlice P WL outA 0 1 := by
    simpa using B.put 0 1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,r₁,h₁⟩ := h.block X.code 12 [iD,oD,sA,inA 0,outA,UInt64.ofNat b.size]
    [(11,inA 0 + UInt64.ofNat b.size),(7,inA 0),(9,outA),(3,sA)] rfl
    ⟨X.p1,X.p2,X.p5,X.inD 0,X.outD,B.length 0,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨_,r₂,h₂⟩ := h₁.loadPrev X.code rfl rfl hy
  obtain ⟨_,r₃,h₃⟩ := h₂.op X.code rfl rfl rfl rfl _ (cmp y 2)
  obtain ⟨_,r₄,h₄⟩ := h₃.block X.code 1 [byteWord a]
    [(13,if y = 2 then 1 else 0),(14,byteWord a),(9,outA),(3,sA)] rfl
    ⟨ha,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨_,r₅,h₅⟩ := h₄.op X.code rfl rfl rfl rfl _ (cmp a 0)
  obtain ⟨_,r₆,h₆⟩ := h₅.block X.code 2 [] [(17,byteWord (thresholdByte a y)),(9,outA),(3,sA)] rfl
    ⟨congrArg some (by
      unfold thresholdByte
      by_cases hy : y = 2 <;> by_cases ha : a = 0 <;> simp [hy,ha]),rfl,rfl,trivial⟩
  obtain ⟨_,r₇,h₇⟩ := h₆.putByte X.code (fun _ => thresholdByte a y) rfl rfl rfl hw
  obtain ⟨z,r₈,h₈⟩ := h₇.block X.code 1 [] [(18,0),(3,sA)] rfl ⟨rfl,rfl,trivial⟩
  exact ⟨z, 20, _, (r₇.first.before (r₁.andThen (r₂.andThen (r₃.andThen (r₄.andThen
    (r₅.andThen r₆)))))).after r₈, h₈, .inr ⟨rfl,.inl rfl,_,_,rfl,rfl,rfl,rfl⟩⟩

end SigabaNeo.Lattices.GPU
