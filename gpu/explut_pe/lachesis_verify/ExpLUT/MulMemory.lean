import ExpLUT.MulSlots

/-! The final peMul output slice including the cleared high towers. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace MulTail
open Switch (unroll words bytes)

def Lane.base (p : Lane) := p.dst+p.offset

def Lane.place (p : Lane) (u : ByteMemory) (i k : Nat) : ByteMemory := fun x =>
  if p.base+8*i ≤ x ∧ x < p.base+8*(i+k) then
    some (byteOf (p.output ((x-p.base)/8)) ((x-p.base)%8))
  else u x

def Lane.result (p : Lane) (u : ByteMemory) :=
  if p.i < p.count then p.place u 0 (words p.L) else u

def Lane.Eligible (p : Lane) (h : Heap) (u : ByteMemory) :=
  p.Ready ∧ Resident p u ∧ p.dst % 8 = 0 ∧ CoveredBytes h p.base (bytes p.L)

variable {p : Lane} {h : Heap} {m n : Bytes} {u : ByteMemory}

private theorem publishOne (ok : p.Ready) (align : p.dst % 8 = 0)
    (room : CoveredBytes h p.base (bytes p.L)) (fr : Fresh m)
    {i : Nat} (hi : i < words p.L) :
    ∃ n, Runs p h m (p.storeAt i) n ∧ Fresh n ∧
      snapshot h n = Replay.storeAt (snapshot h m) (p.base+8*i) 8 (p.output i) := by
  have width : 8*i+8 ≤ bytes p.L := by unfold Switch.words at hi; unfold bytes; omega
  have spanOK : CoveredBytes h (p.base+8*i) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact room (8*i+j) (by omega)
  have aligned : (p.base+8*i)%8 = 0 := by
    simp [Lane.base,Lane.offset,bytes,Nat.add_mod,Nat.mul_mod,align]
  have map (al a : Nat) :
      (p.env h).locate (.sp .global) al a = if a%al = 0 then location h a else none := by
    change ((p.batch 0).launch h).allocLoc al a = _
    simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]
  have loc := replay_span map spanOK (by decide) aligned
  have accept : (Replay.span h (p.base+8*i) 8).all (Dense.checkByte h 32 p.i (p.write h)) = true := by
    apply replay_span_check spanOK
    intro z q lo high
    simp [Lane.write,Dense.ownsByte,Lane.out,denseArray,ok.active]
    unfold Lane.base Lane.offset at lo high
    omega
  obtain ⟨fresh,_,snap⟩ := replay_write_span spanOK fr (p.output i)
  refine ⟨_,Runs.one ⟨_,loc⟩ ?_,fresh,snap⟩
  unfold Lane.base at loc accept
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,accept,publish,event,
    Lane.base]

private theorem putAll (ok : p.Ready) (align : p.dst % 8 = 0)
    (room : CoveredBytes h p.base (bytes p.L)) (fr : Fresh m)
    {i k : Nat} (len : i+k = words p.L) :
    ∃ n, Runs p h m (unroll p.storeAt i k) n ∧ Fresh n ∧
      snapshot h n = p.place (snapshot h m) i k := by
  induction k generalizing i m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,fr,?_⟩
    funext x
    rw [Lane.place,ite_eq_right (by omega)]
  | succ k ih =>
    obtain ⟨r,head,rf,wrote⟩ := publishOne (i := i) ok align room fr (by omega)
    obtain ⟨n,tail,nf,endState⟩ := ih rf (by omega : i+1+k = words p.L)
    refine ⟨n,head.append tail,nf,?_⟩
    rw [endState,wrote]
    funext x
    rw [Lane.place,Lane.place,Replay.storeAt]
    split_ifs <;> first
      | rfl
      | omega
      | rw [show (x-p.base)/8 = i by omega,show (x-p.base)%8 = x-(p.base+8*i) by omega]



end MulTail
open MulTail
open Switch (words)

theorem mul_memory {p : Lane} {h : Heap} {m : Bytes}
    (input : p.Eligible h (snapshot h m)) (fresh : Fresh m) (large : p.L=7 → Saved p m) :
    ∃ n, Runs p h m p.trace n ∧ Fresh n ∧ snapshot h n = p.result (snapshot h m) := by
  obtain ⟨ok,data,align,room⟩ := input
  obtain ⟨s,run,st⟩ := mul_private ok data (show Stable h (snapshot h m) m from ⟨fresh,rfl⟩) large
  obtain ⟨n,write,fr,output⟩ :=
    MulTail.putAll (i := 0) (k := words p.L) ok align room st.1 (by omega)
  refine ⟨n,?_,fr,?_⟩
  · simpa only [Lane.trace,List.append_assoc] using run.append write
  · rw [output,st.2,Lane.result,ite_eq_left ok.active]

#print axioms mul_memory
end ExpLUT
