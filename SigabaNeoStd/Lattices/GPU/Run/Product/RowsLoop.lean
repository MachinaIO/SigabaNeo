import SigabaNeoStd.Lattices.GPU.Run.Product.RowsStep
import SigabaNeoStd.Lattices.GPU.Run.Product.RowsStart

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {pA iD oD sA : UInt64} {s : TState Reg} {L : Lane} {k j m : ℕ}

/-- nvcc decrements the unsigned count by adding 0xfffffffe. -/
private theorem decrement (hm : 2*(m+1) < 2^32) :
    low32 (u (2*(m+1)) + u 4294967294) = u (2*m) := by
  apply UInt64.toNat_inj.mp
  rw [← UInt64.ofNat_add, low32_toNat, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

private theorem pair (h : L.Valid) (hk : k+2*(m+1) = 2*(L.d/2))
    (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 50 (L.loopRegs k (2*(m+1)))) :
    ∃ z, Reach Q WL s z [] ∧
      Abs z 162 ((155,if m=0 then 0 else 1)::L.loopRegs (k+2) (2*m)) := by
  have hc := X.code
  have hd := h.digit_bound
  obtain ⟨a,ra,ha⟩ := hs.block (WL := WL) hc 1 [] (Copy.first.input L k (2*(m+1))) rfl
    ⟨congrArg some (low32_ofNat (by omega : k < 2^32)),by live⟩
  obtain ⟨b,rb,hb⟩ := pairedStep h (by omega : k < L.d) .first X (m := 2*(m+1)) ha
  have inc : low32 (low32 (u k+u 1)) = u (k+1) := by
    rw [← UInt64.ofNat_add,low32_ofNat (by omega),low32_ofNat (by omega)]
  obtain ⟨v,rv,hv⟩ := hb.block (WL := WL) hc 2 []
    (Copy.second.input L (k+1) (2*(m+1))) rfl ⟨congrArg some inc,by live⟩
  obtain ⟨w,rw',hw⟩ := pairedStep h (by omega : k+1 < L.d) .second X (m := 2*(m+1)) hv
  have inc2 : low32 (u k+u 2) = u (k+2) := by
    rw [← UInt64.ofNat_add,low32_ofNat (by omega)]
  have dec := decrement (by omega : 2*(m+1) < 2^32)
  have guard : (if (low32 (u (2*(m+1)) + u 4294967294)).toNat % 2^32 = (u 0).toNat % 2^32
      then (0:UInt64) else 1) = if m=0 then 0 else 1 := by
    rw [dec, guard_zero (by omega)]
    simp
  obtain ⟨z,rz,hz⟩ := hw.block (WL := WL) hc 3 []
    ((155,if m=0 then 0 else 1)::L.loopRegs (k+2) (2*m)) rfl
    ⟨congrArg some guard,congrArg some inc2,congrArg some dec,by live⟩
  exact ⟨z,ra.andThen (rb.andThen (rv.andThen (rw'.andThen rz))),hz⟩

/-- At pc 50 the accumulators include exactly the first k digits.
The loop consumes two more and stops when no complete pair remains. -/
private theorem pairs (h : L.Valid) (hm : 0 < m) (hk : k+2*m = 2*(L.d/2))
    (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 50 (L.loopRegs k (2*m))) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 164 (L.tailRegs (2*(L.d/2))) := by
  induction m generalizing k s with
  | zero => omega
  | succ m ih =>
    obtain ⟨a,ra,ha⟩ := pair h hk X hs
    by_cases hm0 : m = 0
    · subst m
      obtain ⟨b,rb,hb⟩ := ha.fall (WL := WL) X.code (r := 155) (t := 50) rfl rfl
      have he : k+2 = 2*(L.d/2) := by omega
      rw [← he]
      have hd := h.digit_bound
      obtain ⟨v,rv,hv⟩ := hb.block (WL := WL) X.code 1 [] (L.tailRegs (k+2)) rfl
        ⟨congrArg some (low32_ofNat (by omega : k+2 < 2^32)),by live⟩
      exact ⟨v,ra.andThen (rb.andThen rv),hv⟩
    · obtain ⟨b,rb,hb⟩ := ha.taken (WL := WL) X.code (r := 155) (t := 50)
        (v := if m=0 then 0 else 1) rfl rfl (by simp [hm0])
      have hh : Abs b 50 (L.loopRegs (k+2) (2*m)) := hb.sub (Live.sub (by live))
      obtain ⟨v,rv,hv⟩ := ih (k := k+2) (by omega) (by omega) hh
      exact ⟨v,ra.andThen (rb.andThen rv),hv⟩

theorem pairedLoop (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 45 L.startRegs) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 164 (L.tailRegs (2*(L.d/2))) := by
  by_cases h1 : L.d = 1
  · obtain ⟨a,ra,ha⟩ := hs.taken (WL := WL) X.code (r := 42) (t := 164)
      (v := if L.d = 1 then 1 else 0) rfl rfl (by simp [h1])
    rw [show 2*(L.d/2) = 0 by omega]
    exact ⟨a,ra,ha.sub (Live.sub (by live))⟩
  · have hg : look L.startRegs 42 = some 0 :=
      congrArg some (show (if L.d = 1 then (1:UInt64) else 0) = 0 by rw [ite_eq_right h1])
    obtain ⟨a,ra,ha⟩ := hs.fall (WL := WL) X.code (r := 42) (t := 164) rfl hg
    have hd := h.digit_bound
    have hp := h.digit_pos
    have hm : low32 (u L.d - u (L.d%2)) = u (2*(L.d/2)) := by
      rw [← UInt64.ofNat_sub (by omega), low32_ofNat (by omega)]
      congr 1; omega
    obtain ⟨b,rb,hb⟩ := ha.block (WL := WL) X.code 4 [] (L.loopRegs 0 (2*(L.d/2)))
      rfl ⟨rfl, congrArg some hm,by live⟩
    obtain ⟨v,rv,hv⟩ := pairs h (by omega : 0 < L.d/2) (k := 0) (by omega) X hb
    exact ⟨v,ra.andThen (rb.andThen rv),hv⟩

theorem pairedTail (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 164 (L.tailRegs (2*(L.d/2)))) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 224 L.doneRegs := by
  have hd := h.digit_bound
  have guard : (if (low32 (low32 (u L.d) &&& u 1)).toNat % 2^32 = (u 0).toNat % 2^32
      then (1:UInt64) else 0) = if L.d%2=0 then 1 else 0 := by
    rw [low32_ofNat hd, parity L.d, toNat32 (by omega), toNat32 (by decide : 0 < 2^32)]
  obtain ⟨a,ra,ha⟩ := hs.block (WL := WL) X.code 3 []
    ((158,if L.d%2=0 then 1 else 0)::L.tailRegs (2*(L.d/2))) rfl
    ⟨congrArg some guard,by live⟩
  by_cases hev : L.d%2 = 0
  · obtain ⟨b,rb,hb⟩ := ha.taken (WL := WL) X.code (r := 158) (t := 224)
      (v := if L.d%2=0 then 1 else 0) rfl rfl (by simp [hev])
    rw [show 2*(L.d/2) = L.d by omega] at hb
    exact ⟨b,ra.andThen rb,hb.sub (Live.sub (by live))⟩
  · have hg : look ((158,if L.d%2=0 then 1 else 0)::L.tailRegs (2*(L.d/2))) 158 = some (0:UInt64) :=
      congrArg some (show (if L.d%2 = 0 then (1:UInt64) else 0) = 0 by rw [ite_eq_right hev])
    obtain ⟨b,rb,hb⟩ := ha.fall (WL := WL) X.code (r := 158) (t := 224) rfl hg
    obtain ⟨v,rv,hv⟩ := pairedStep h (by omega : 2*(L.d/2) < L.d) .tail X (m := 0)
      (hb.sub (Live.sub (by live)))
    obtain ⟨w,rw',hw⟩ := hv.jump (WL := WL) X.code (t := 224) rfl
    unfold Copy.output at hw
    rw [show 2*(L.d/2)+1 = L.d by omega] at hw
    exact ⟨w,ra.andThen (rb.andThen (rv.andThen rw')),hw⟩

end SigabaNeo.Lattices.GPU.Product
