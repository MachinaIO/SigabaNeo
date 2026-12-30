import SigabaNeoStd.Lattices.GPU.Run.Product.RowsLane

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {pA iD oD sA : UInt64} {s : TState Reg} {L : Lane} {k j m : ℕ}

private def params (L : Lane) (iD oD : UInt64) : SymRegs :=
  [(0,u 256),(1,u L.c),(2,u L.t),(5,oD),(7,u L.d),(8,u L.d),(9,u L.d),
    (10,u L.e),(11,u L.e),(12,u L.e),(14,u 8192),(15,u 8192),
    (16,iD),(18,L.inA 0),(20,L.inA 1)]

private def pointers (L : Lane) : SymRegs :=
  [(0,u 256),(1,u L.c),(2,u L.t),(7,u L.d),(8,u L.d),(9,u L.d),
    (10,u L.e),(11,u L.e),(14,u 8192),(15,u 8192),(18,L.inA 0),
    (20,L.inA 1),(24,u L.i),(28,L.outA),(30,L.inA 2)]

private theorem loadArgs (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 0 (entryRegs true L.c L.t)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 29 (pointers L) := by
  have hc := X.code
  have hd := h.digit_bound
  have he := h.range.small
  obtain ⟨a,ra,ha⟩ := hs.block (WL := WL) hc 18
    [pA,iD,oD,u L.d,u L.e,u 8192,L.inA 0,L.inA 1] (params L iD oD) rfl
    ⟨X.p0,X.p1,X.p2,X.prm 0 (by simp [pairedParams]),X.prm 1 (by simp [pairedParams]),
      X.prm 2 (by simp [pairedParams]),X.inD 0,X.inD 1,rfl,rfl,rfl,rfl,rfl,
      congrArg some (mask hd),congrArg some (low32_ofNat hd),rfl,
      congrArg some (mask he),congrArg some (low32_ofNat he),by live⟩
  have hid : low32 (u L.c*u 256+u L.t) = u L.i := lane_id h.idx
  have hg : (if (low32 (u 8192 * u L.e)).toNat % 2^32 ≤
        (low32 (u L.c * u 256 + u L.t)).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
    rw [hid, total h.range, guard_false h.range h.lane]
  obtain ⟨b,rb,hb⟩ := ha.block (WL := WL) hc 6 []
    ((24,u L.i)::(26,0)::params L iD oD) rfl
    ⟨congrArg some hid,congrArg some hg,by live⟩
  obtain ⟨v,rv,hv⟩ := hb.fall (WL := WL) hc (r := 26) (t := 240) rfl rfl
  obtain ⟨w,rw',hw⟩ := hv.block (WL := WL) hc 4 [L.outA,L.inA 2] (pointers L) rfl
    ⟨X.outD,X.inD 2,by live⟩
  exact ⟨w,ra.andThen (rb.andThen (rv.andThen rw')),hw⟩

private def loaded (L : Lane) : SymRegs :=
  [(9,u L.d),(7,u L.d),(8,u L.d),(11,u L.e),(18,L.inA 0),(20,L.inA 1),
    (37,L.q),(38,L.r)] ++ L.outRegs

private theorem table (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 29 (pointers L)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 39 (loaded L) := by
  have hc := X.code
  have hi := h.idx
  have hk : L.i/8192 < 2^32 := by omega
  obtain ⟨a,ra,ha⟩ := Index.divide (WL := WL) hs hc false 32 (dst := 31)
    (a := .reg 24) (b := .reg 15) rfl L.i 8192 (by decide) hi (by decide) (by decide) rfl
  obtain ⟨b,rb,hb⟩ := ha.block (WL := WL) hc 3 []
    ((31,u (L.i/8192))::(33,u (L.i%8192))::(34,u (L.i/8192))::pointers L) rfl
    ⟨rfl,congrArg some (rem_degree hi),congrArg some (low32_ofNat hk),by live⟩
  obtain ⟨v,rv,hv⟩ := Index.wide (WL := WL) hb hc (dst := 35)
    (a := .reg 31) (b := .imm 393344) rfl (L.i/8192) 393344 hk (by decide) rfl
  have ht := h.slot_bound
  have hq : RdG Q WL (address (L.inA 2) (slot L.i)) L.q :=
    X.rd 2 _ (by change slot L.i < 49168*L.e; omega)
  have hr : RdG Q WL (address (L.inA 2) (slot L.i+1)) L.r := X.rd 2 _ ht
  rw [← address_step] at hr
  unfold address at hq hr
  have he := table_offset L.i
  unfold u at he
  rw [← he] at hq hr
  have hz : (if (u L.d).toNat % 2^32 = (u 0).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
    rw [toNat32 h.digit_bound,toNat32 (by decide : 0 < 2^32),ite_eq_right h.digit_pos.ne']
  obtain ⟨w,rw',hw⟩ := hv.block (WL := WL) hc 4 [L.q,L.r]
    ((39,0)::loaded L) rfl ⟨hq,hr,congrArg some hz,by live⟩
  obtain ⟨z,rz,hz⟩ := hw.fall (WL := WL) hc (r := 39) (t := 222) rfl rfl
  exact ⟨z,ra.andThen (rb.andThen (rv.andThen (rw'.andThen rz))),hz.sub (Live.sub (by live))⟩

theorem pairedStart (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 0 (entryRegs true L.c L.t)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 45 L.startRegs := by
  obtain ⟨a,ra,ha⟩ := loadArgs h X hs
  obtain ⟨b,rb,hb⟩ := table h X ha
  have he : (if (u L.d).toNat % 2^32 = (u 1).toNat % 2^32 then (1:UInt64) else 0) =
      if L.d = 1 then 1 else 0 := by
    rw [toNat32 h.digit_bound,toNat32 (by decide : 1 < 2^32)]
  obtain ⟨v,rv,hv⟩ := hb.block (WL := WL) X.code 6 []
    ((40,u (L.i%8192))::(41,u (L.d%2))::(42,if L.d = 1 then 1 else 0)::
      (43,0)::(44,0)::(45,0)::loaded L) rfl
    ⟨congrArg some (low32_ofNat (by omega : L.i%8192 < 2^32)),
      congrArg some (parity L.d),congrArg some he,by live⟩
  exact ⟨v,ra.andThen (rb.andThen rv),hv.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Product
