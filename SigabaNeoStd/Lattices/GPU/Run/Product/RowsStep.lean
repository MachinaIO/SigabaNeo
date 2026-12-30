import SigabaNeoStd.Lattices.GPU.Run.Product.RowsLane

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-- nvcc places the same multiply-accumulate block at three program
counters, with a distinct choice of registers at each occurrence. -/
inductive Copy where
  | first | second | tail

namespace Copy
def pc : Copy → ℕ
  | .first => 51
  | .second => 106
  | .tail => 168

def input (L : Lane) (k m : ℕ) : Copy → SymRegs
  | .first => (48,u k)::L.loopRegs k m
  | .second => (103,u k)::(82,L.sum 0 k)::(101,L.sum L.d k)::
      (47,u (k-1))::(46,u m)::L.fixed
  | .tail => L.tailRegs k

def output (L : Lane) (k m : ℕ) : Copy → SymRegs
  | .first => (82,L.sum 0 (k+1))::(101,L.sum L.d (k+1))::(47,u k)::(46,u m)::L.fixed
  | .second => (45,L.sum 0 (k+1))::(44,L.sum L.d (k+1))::(47,u (k-1))::(46,u m)::L.fixed
  | .tail => (45,L.sum 0 (k+1))::(44,L.sum L.d (k+1))::L.outRegs

def digitAddr : Copy → ℕ | .first => 54 | .second => 109 | .tail => 164
def digit : Copy → ℕ | .first => 63 | .second => 118 | .tail => 173
def sumA : Copy → ℕ | .first => 82 | _ => 45

def pointers (L : Lane) (k m : ℕ) (p : Copy) : SymRegs :=
  (p.digitAddr,address (L.inA 0) (k*L.n+L.i))::
  (p.digitAddr+1,address (L.inA 1) (k*L.n+L.i))::
  (p.digitAddr+8,address (L.inA 1) ((L.d+k)*L.n+L.i))::p.input L k m

/-- The tail overwrites r45, so its previous value is dead after the first sum. -/
def liveAfterA (L : Lane) (k m : ℕ) (p : Copy) : SymRegs :=
  match p with
  | .tail => (172,address (L.inA 1) ((L.d+k)*L.n+L.i))::(44,L.sum L.d k)::L.fixed
  | _ => p.pointers L k m
end Copy

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {pA iD oD sA : UInt64} {s : TState Reg} {L : Lane} {k j m : ℕ}

private theorem advance (h : L.Valid) (hk : k < L.d) (p : Copy)
    (hc : (Q.env default).code = pairedCode) (hs : Abs s p.pc (p.input L k m)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z (p.pc+14) (p.pointers L k m) := by
  have hd := digit_offset h hk
  have hr := key_offset h hk
  exact hs.block (WL := WL) hc 14 [] _ (by cases p <;> rfl) (by
    cases p <;> exact ⟨congrArg (fun x => some (L.inA 0+x)) hd,
      congrArg (fun x => some (L.inA 1+x)) hd,congrArg (fun x => some (L.inA 1+x)) hr,by live⟩)

theorem pairedStep (h : L.Valid) (hk : k < L.d) (p : Copy) (X : Context Q WL pairedCode (2*width L.e) (pairedParams L.d L.e)
      (pairedSizes L.d L.e) L.ins pA iD oD L.inA L.outA sA)
    (hs : Abs s p.pc (p.input L k m)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z (p.pc+53) (p.output L k m) := by
  have hc := X.code
  obtain ⟨a,ra,ha⟩ := advance (WL := WL) h hk p hc hs
  let x := L.digits (k*L.n+L.i)
  let ka := L.weights (k*L.n+L.i)
  let kb := L.weights ((L.d+k)*L.n+L.i)
  have hka : k*L.n+L.i < 2*L.d*L.n := by
    have := Nat.mul_le_mul_right L.n (show L.d ≤ 2*L.d by omega)
    have := (h.bounds hk).1
    omega
  have ha0 := X.rd 0 _ (h.bounds hk).1
  have ha1 := X.rd 1 _ hka
  have hb1 := X.rd 1 _ (h.bounds hk).2
  have eqA : predSub L.q (predSub L.q (predSub L.q (estimateRem L.q L.r x ka)) + L.sum 0 k) =
      L.sum 0 (k+1) := by
    rw [mac_eval, Lane.sum_step, Nat.zero_add]
  have eqB : predSub L.q (predSub L.q (predSub L.q (estimateRem L.q L.r x kb)) + L.sum L.d k) =
      L.sum L.d (k+1) := by
    rw [mac_eval, Lane.sum_step]
  obtain ⟨b,rb,hb⟩ := ha.block (WL := WL) hc 20 [x,ka]
    ((p.sumA,L.sum 0 (k+1))::(p.digit,x)::p.liveAfterA L k m) (by cases p <;> rfl)
    (by cases p <;> exact ⟨ha0,ha1,congrArg some eqA,by live⟩)
  obtain ⟨v,rv,hv⟩ := hb.block (WL := WL) hc 19 [kb] (p.output L k m)
    (by cases p <;> rfl) (by cases p <;> exact ⟨hb1,rfl,congrArg some eqB,by live⟩)
  exact ⟨v,ra.andThen (rb.andThen rv), by rw [show p.pc+53 = p.pc+14+20+19 by omega]; exact hv⟩

end SigabaNeo.Lattices.GPU.Product
