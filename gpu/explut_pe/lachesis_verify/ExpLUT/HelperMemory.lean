import ExpLUT.HelperSlots
import ExpLUT.HelperFinish

/-! Ordered reads and publication of the helper lane. The output operation
includes the zero half and an exact frame outside the destination slot. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Helper
open Switch (unroll)

def Lane.base (p : Lane) := p.dst+p.offset

def Lane.place (p : Lane) (u : ByteMemory) (i k : Nat) : ByteMemory := fun x =>
  if p.base+8*i ≤ x ∧ x < p.base+8*(i+k) then
    some (byteOf (p.output ((x-p.base)/8)) ((x-p.base)%8))
  else u x

def Lane.result (p : Lane) (u : ByteMemory) :=
  if p.i < p.count then p.place u 0 (words p.L) else u

def Lane.Eligible (p : Lane) (h : Heap) (u : ByteMemory) :=
  p.Ready ∧ Resident p u ∧ p.dst % 8 = 0 ∧ CoveredBytes h p.base (bytes p.L)

def Lane.Succeeds (p : Lane) (h : Heap) (m n : Bytes) (fuel : Nat) :=
  let e := p.env h
  ∃ f, Checked.drive (p.accept h) e (p.init h) e.code.toArray fuel {pc := e.entry} m =
    some ⟨f,n⟩ ∧ f.pc = e.code.length

variable {p : Lane} {h : Heap} {m n : Bytes} {u : ByteMemory} {fuel : Nat}

private theorem put (ok : p.Ready) (align : p.dst % 8 = 0)
    (room : CoveredBytes h p.base (bytes p.L)) (fr : Fresh m)
    {i : Nat} (hi : i < words p.L) :
    ∃ n, Runs p h m (p.storeAt i) n ∧ Fresh n ∧
      snapshot h n = Replay.storeAt (snapshot h m) (p.base+8*i) 8 (p.output i) := by
  have width : 8*i+8 ≤ bytes p.L := by unfold words Switch.words at hi; unfold bytes Switch.bytes; omega
  have spanOK : CoveredBytes h (p.base+8*i) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact room (8*i+j) (by omega)
  have aligned : (p.base+8*i)%8 = 0 := by
    simp [Lane.base,Lane.offset,bytes,Switch.bytes,Nat.add_mod,Nat.mul_mod,align]
  have map (al a : Nat) :
      (p.env h).locate (.sp .global) al a = if a%al = 0 then location h a else none := by
    change ((p.batch 0).launch h).allocLoc al a = _
    simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]
  have loc := replay_span map spanOK (by decide) aligned
  have accept : (span h (p.base+8*i) 8).all (Dense.checkByte h 32 p.i (p.write h)) = true := by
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
    obtain ⟨r,head,rf,wrote⟩ := put (i := i) ok align room fr (by omega)
    obtain ⟨n,tail,nf,endState⟩ := ih rf (by omega : i+1+k = words p.L)
    refine ⟨n,head.append tail,nf,?_⟩
    rw [endState,wrote]
    funext x
    rw [Lane.place,Lane.place,Replay.storeAt]
    split_ifs <;> first
      | rfl
      | omega
      | rw [show (x-p.base)/8 = i by omega,show (x-p.base)%8 = x-(p.base+8*i) by omega]


private theorem reads (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (align : p.dst%8 = 0) (onl : p.online) {j i n : Nat} (hj : j < p.L) (len : i+n = 16) :
    Runs p h m (unroll (p.update j) i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have read := helper_prior ok data st align onl hj (show i < 16 by omega)
    have mod := helper_mod ok data st hj
    rw [unroll]
    apply Runs.append _ (ih (by omega))
    unfold Lane.update
    split_ifs <;> try simp only [List.append_nil,List.nil_append]
    · exact (mod.append read).append mod
    · exact mod.append read
    · exact read.append mod
    · exact read

private theorem extra (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (align : p.dst%8 = 0) : Runs p h m p.extra m := by
  unfold Lane.extra
  split
  next onl =>
    suffices ∀ j n, j+n = p.L →
        Runs p h m (unroll (fun a => unroll (p.update a) 0 16) j n) m from this _ _ (by omega)
    intro j n
    induction n generalizing j with
    | zero => exact fun _ => Runs.nil _ _ _
    | succ n ih =>
      intro len
      exact (reads ok data st align onl (j := j) (i := 0) (n := 16) (by omega) rfl).append
        (ih (j+1) (by omega))
  next => exact Runs.nil _ _ _

end Helper
open Helper

theorem helper_memory {p : Lane} {h : Heap} {m : Bytes}
    (input : p.Eligible h (snapshot h m)) (fit : p.Fits) (fresh : Fresh m) :
    ∃ n, Runs p h m p.trace n ∧ Fresh n ∧ snapshot h n = p.result (snapshot h m) := by
  obtain ⟨ok,data,align,room⟩ := input
  obtain ⟨s,run,st⟩ := helper_private ok data (show Stable h (snapshot h m) m from ⟨fresh,rfl⟩)
  have args := (helper_args (h := h) ok.shape fit fresh).1
  have dst := (helper_args (h := h) ok.shape fit st.1).2
  have read := Helper.extra ok data st align
  obtain ⟨n,write,fr,output⟩ :=
    Helper.putAll (i := 0) (k := Helper.words p.L) ok align room st.1 (by omega)
  refine ⟨n,?_,fr,?_⟩
  · have all := args.append (run.append (dst.append (read.append write)))
    simpa only [Lane.trace,Lane.final,List.append_assoc,List.cons_append,List.nil_append] using all
  · rw [output,st.2,Lane.result,ite_eq_left ok.active]

#print axioms helper_memory
end ExpLUT
