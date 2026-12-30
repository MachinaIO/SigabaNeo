import SigabaNeoStd.Lattices.GPU.Run.Product.RowsLane

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {pA iD oD sA : UInt64} {s : TState Reg} {L : Lane} {k j m : ℕ}

def Lane.writes (L : Lane) := [(L.i,L.sum 0 L.d),(L.n+L.i,L.sum L.d L.d)]

theorem pairedStore (h : L.Valid) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s 224 L.doneRegs) :
    Complete Q WL s L.i L.writes := by
  have hc := X.code
  have hi := h.idx
  have hlt := h.lane
  have he := h.range.small
  have hl : L.i/8192 + L.e < 2^32 := by
    have hb : 8192*L.e < 2^32 := h.range.bound
    omega
  have h33 := low32_ofNat (by omega : L.i%8192 < 2^32)
  have h0 : shl64 (u 8192 * u (L.i/8192) + low32 (u (L.i%8192))) (u 3) = u (8*L.i) := by
    rw [h33,offset hi]
  obtain ⟨a,ra,ha⟩ := hs.block (WL := WL) hc 7 []
    ((216,address L.outA L.i)::(210,u L.e)::(211,L.outA)::(213,u (L.i%8192))::L.doneRegs)
    rfl ⟨congrArg (fun x => some (L.outA+x)) h0,congrArg some (low32_ofNat he),
      rfl,congrArg some h33,by live⟩
  obtain ⟨b,rb,hb⟩ := ha.store hc L.i (a := .disp 216 64 0) (b := .reg 45)
    (v := L.sum 0 L.d) rfl rfl rfl (X.wr _ (by change L.i < 2*L.n; omega))
  have h1 : shl64 (u 8192 * low32 (low32 (low32 (u (L.i/8192)) + u L.e)) +
      u (L.i%8192)) (u 3) = u (8*(L.n+L.i)) := by
    rw [low32_ofNat (by omega), ← UInt64.ofNat_add, low32_ofNat hl, low32_ofNat hl]
    simpa only [one_mul] using offset_next h.range hlt (by decide : 1 ≤ 2)
  obtain ⟨v,rv,hv⟩ := hb.block (WL := WL) hc 7 []
    [(223,address L.outA (L.n+L.i)),(44,L.sum L.d L.d),(0,256),(1,u L.c),(2,u L.t)]
    rfl ⟨congrArg (fun x => some (L.outA+x)) h1,by live⟩
  obtain ⟨w,rw',hw⟩ := hv.store hc (L.n+L.i) (a := .disp 223 64 0) (b := .reg 44)
    (v := L.sum L.d L.d) rfl rfl rfl (X.wr _ (by change L.n+L.i < 2*L.n; omega))
  have hg : (if (low32 (u L.c * u 256 + u L.t)).toNat % 2^32 = (u 0).toNat % 2^32
      then (0:UInt64) else 1) = if L.i = 0 then 0 else 1 := by
    rw [lane_id hi, guard_zero hi]
  obtain ⟨z,rz,hz⟩ := hw.block (WL := WL) hc 5 []
    [(228,if L.i = 0 then 0 else 1)] rfl ⟨congrArg some hg,trivial⟩
  have r := (ra.andThen rb).trans (rv.andThen (rw'.andThen' rz)) (by
    simp only [List.mem_singleton, forall_eq]; omega)
  refine status (reg := 228) (dest := 250) hc r hz rfl rfl rfl ?_
  intro hi0 a' ha'
  obtain ⟨j,rj,hj⟩ := ha'.block (WL := WL) hc 3 [sA] [(230,sA),(231,0)] rfl
    ⟨X.p5, by live⟩
  have hst : (Q.env default).code[j.pc]? =
      some (none, .st .weak (.sp .global) 4 (.disp 230 64 0) [.reg 231]) := by
    rw [hc,hj.2.1]; rfl
  exact ⟨j.adv, Prologue.zero rj hi0 hj.1 hst (symSrc_sound (P := Q) hj rfl)
    (symSrc_sound (P := Q) (x := 0) hj rfl) X.status X.statusWrites,
    hj.1, congrArg (· + 1) hj.2.1⟩

end SigabaNeo.Lattices.GPU.Product
