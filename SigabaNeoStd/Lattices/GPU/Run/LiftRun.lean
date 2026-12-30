import SigabaNeoStd.Lattices.GPU.Run.Bytes
import SigabaNeoStd.Lattices.GPU.Decode.Lift

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem liftOk : KernelOk lift_prog.decoded lift_kernel.body
    "tfhe_lift_param_0" "tfhe_lift_param_1" "tfhe_lift_param_2"
    "tfhe_lift_param_3" "tfhe_lift_param_4" "tfhe_lift_param_5" := by
  check_abi lift_prog lift_kernel

private def loopRegs (i o a : UInt64) (k : ℕ) : SymRegs :=
  [(14,i + UInt64.ofNat k), (12,o + UInt64.ofNat k), (9,-UInt64.ofNat (k+1)), (2,a)]

private theorem nz {k : ℕ} (lo : 0 < k) (hi : k < 2^64) : UInt64.ofNat k ≠ 0 := by
  intro he
  have h := congrArg UInt64.toNat he
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi] at h
  exact lo.ne' h

private theorem decrement (k : ℕ) :
    UInt64.ofNat (k+1) + UInt64.ofNat 18446744073709551615 = UInt64.ofNat k := by
  rw [UInt64.ofNat_add, show UInt64.ofNat 18446744073709551615 = -UInt64.ofNat 1 by decide,
    ← UInt64.sub_eq_add_neg, UInt64.add_sub_cancel]

private theorem offsetBack (k : ℕ) (hk : 0 < k) :
    UInt64.ofNat k + UInt64.ofNat 18446744073709551615 = UInt64.ofNat (k-1) := by
  rw [show UInt64.ofNat 18446744073709551615 = -UInt64.ofNat 1 by decide,
    ← UInt64.sub_eq_add_neg, UInt64.ofNat_sub hk]

private theorem advance (k : ℕ) :
    -UInt64.ofNat (k+1) + UInt64.ofNat 1 = -UInt64.ofNat k := by
  rw [UInt64.ofNat_add, UInt64.neg_add, UInt64.sub_add_cancel]

/-- At the loop header the live pointers already refer to the last
remaining byte. The counter moves from -length up to zero. -/
private theorem copyLoop {T : Type} [Subsingleton T] [Inhabited T]
    {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop} {b : ByteArray}
    {iD : UInt64} {inA : Fin 1 → UInt64} {o a : UInt64}
    (B : ByteAccess P WL b.size (fun _ : Fin 1 => b) iD inA o)
    (hc : (P.env default).code = lift_kernel.body)
    (k : ℕ) (hk : k < b.size) (hi : b.size < 2^64)
    (s : TState Reg) (h : Abs s 16 (loopRegs (inA 0) o a k)) :
    ∃ z, Covers P WL s z (k+1) (byteAt b) ∧ Abs z 23 [(2,a)] := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    obtain ⟨_,r₁,h₁⟩ := h.block hc 1 [byteWord (byteAt b k)]
      [(15,byteWord (byteAt b k)),(14,inA 0 + UInt64.ofNat k),(12,o + UInt64.ofNat k),
        (9,-UInt64.ofNat (k+1)),(2,a)] rfl ⟨B.byte 0 k hk,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨_,r₂,h₂⟩ := h₁.putByte hc (byteAt b) rfl rfl rfl
      (B.put k 1 (by decide) (by decide) (Nat.mod_one _) hk)
    obtain ⟨_,r₃,h₃⟩ := h₂.block hc 4 []
      [(16,if -UInt64.ofNat k = 0 then 0 else 1),(2,a),
        (14,inA 0 + UInt64.ofNat k + UInt64.ofNat 18446744073709551615),
        (12,o + UInt64.ofNat k + UInt64.ofNat 18446744073709551615),(9,-UInt64.ofNat k)] rfl
      ⟨congrArg some (by rw [advance]; rfl),rfl,rfl,rfl,congrArg some (advance k),trivial⟩
    cases k with
    | zero =>
      obtain ⟨z,r₄,h₄⟩ := h₃.fall hc rfl rfl
      exact ⟨z, (r₂.first.before r₁).after (r₃.andThen r₄), h₄.sub (Live.sub ⟨rfl,trivial⟩)⟩
    | succ j =>
      have hj : -UInt64.ofNat (j+1) ≠ 0 := by
        intro eq
        have hzero := UInt64.add_left_neg (UInt64.ofNat (j+1))
        rw [eq, UInt64.zero_add] at hzero
        exact nz (by omega) (by omega) hzero
      obtain ⟨z,r₄,h₄⟩ := h₃.taken hc rfl rfl (by rw [ite_eq_right hj]; decide)
      rw [UInt64.add_assoc (inA 0), UInt64.add_assoc o, decrement] at h₄
      obtain ⟨u,ru,hu⟩ := ih j (by omega) (by omega) z
        (h₄.sub (Live.sub ⟨rfl,rfl,rfl,rfl,trivial⟩))
      exact ⟨u, ((ru.before (r₃.andThen r₄)).prepend r₂).before r₁,hu⟩

theorem lift_terminates (params : List UInt64) (b : ByteArray) (hn : 0 < b.size)
    (hi : b.size < 2^64) :
    ptxSemantics.Terminates lift_prog (some singleThreadPtxConfig) params 1 1 (fun _ => b)
      (fun _ => 8) ByteArray.empty (fun _ => b.size) (fun _ => 8) 0 [] 0 (fun _ => b) := by
  refine terminates_of_bytes liftOk (N := 0) (size := b.size) (Nat.zero_le _)
    params (fun _ => 0) (fun _ => b) (fun _ => Nat.zero_le _) ByteArray.empty
    0 true (byteAt b) _ rfl (byteAt_eq _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X B st h
  obtain ⟨_,r₁,h₁⟩ := h.block X.code 6 [iD,oD,sA,UInt64.ofNat b.size]
    [(1,oD),(2,sA),(3,iD),(4,UInt64.ofNat b.size),(5,0)] rfl
    ⟨X.p1,X.p2,X.p5,B.length 0,rfl,rfl,rfl,rfl,
      congrArg some (ite_eq_right (nz hn hi)),trivial⟩
  obtain ⟨_,r₂,h₂⟩ := h₁.fall X.code rfl rfl
  obtain ⟨_,r₃,h₃⟩ := h₂.block X.code 3 [inA 0,outA]
    [(2,sA),(4,UInt64.ofNat b.size),(6,inA 0),(8,outA)] rfl
    ⟨X.inD 0,X.outD,rfl,rfl,rfl,rfl,trivial⟩
  have hn' : (AluOp.neg 64).apply [(UInt64.ofNat b.size).toNat] =
      (-UInt64.ofNat b.size).toNat := by
    simpa [AluOp.apply, UInt64.sub_eq_add_neg] using ofInt_sub_u64 0 (UInt64.ofNat b.size)
  obtain ⟨_,r₄,h₄⟩ := h₃.op X.code rfl rfl rfl rfl _ hn'
  obtain ⟨_,r₅,h₅⟩ := h₄.block X.code 5 [] (loopRegs (inA 0) outA sA (b.size-1)) rfl
    ⟨congrArg some (congrArg (inA 0 + ·) (offsetBack b.size hn)),
      congrArg some (congrArg (outA + ·) (offsetBack b.size hn)),
      congrArg some (by rw [Nat.sub_add_cancel hn]), rfl,trivial⟩
  obtain ⟨_,r₆,h₆⟩ := copyLoop B X.code (b.size-1) (by omega) hi _ h₅
  rw [Nat.sub_add_cancel hn] at r₆
  obtain ⟨z,r₇,h₇⟩ := h₆.block X.code 2 [] [(17,sA),(18,0)] rfl ⟨rfl,rfl,trivial⟩
  exact ⟨z,25,_, (r₆.before (r₁.andThen (r₂.andThen (r₃.andThen (r₄.andThen r₅))))).after r₇,
    h₇, .inr ⟨rfl,.inl rfl,_,_,rfl,rfl,rfl,rfl⟩⟩

end SigabaNeo.Lattices.GPU
