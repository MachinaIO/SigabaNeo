import ExpLUT.DigitSlots
import ExpLUT.DigitLength

/-! End-to-end digit execution at a physical lane. The output operation
includes the zero half and an exact frame outside the destination slot. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Digit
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
      snapshot h n = storeAt (snapshot h m) (p.base+8*i) 8 (p.output i) := by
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
    rw [Lane.place,Lane.place,storeAt]
    split_ifs <;> first
      | rfl
      | omega
      | rw [show (x-p.base)/8 = i by omega,show (x-p.base)%8 = x-(p.base+8*i) by omega]

private theorem launch (p : Lane) (h : Heap) (inside : p.i < (p.count+31)/32*32) :
    (p.env h).initial 0 = some 32 ∧
    (p.env h).initial 1 = some (p.i/32) ∧
    (p.env h).initial 2 = some (p.i%32) := by
  have hc : p.i/32 < (p.count+31)/32 := by omega
  simp [Lane.env,Lane.batch,Batch.env,Batch.launch,kernel,KLaunch.env,threadEnv,sregOf,coord,pos,
    Nat.mod_eq_of_lt hc]

def Lane.masked (p : Lane) (h : Heap) := { p.env h with code := program p.L Checked.impossible }

private theorem replaySuccess {tr} (mem : Runs p h m tr n) (shape : p.L = 4 ∨ p.L = 7)
    (cert : Cert (p.masked h) (fun _ => False) (p.masked h).start (program p.L Checked.impossible) tr)
    (fuelOK : (tr.length+1)*3001 ≤ fuel) : p.Succeeds h m n fuel := by
  have path := prefixCert cert rfl rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have bounded (pc : Nat) : Digit.rank p.L pc < 3001 := by
    unfold Digit.rank Checked.credit
    split_ifs <;> omega
  exact progress_checked_mask (e := p.env h) (accept := p.accept h)
    (digit_rank shape).2 (digit_rank shape).1 bounded rfl path fuelOK mem.publish

end Digit
open Digit

theorem digit_success {p : Lane} {h : Heap} {m : Bytes} {fuel : Nat}
    (shape : p.L = 4 ∨ p.L = 7) (fit : p.Fits)
    (inside : p.i < (p.count+31)/32*32) (safe : p.count+31 < 2^31)
    (input : p.i < p.count → p.Eligible h (snapshot h m))
    (fresh : Fresh m) (fuelOK : (22+289*p.L)*3001 ≤ fuel) :
    ∃ n, p.Succeeds h m n fuel ∧ Fresh n ∧ snapshot h n = p.result (snapshot h m) := by
  obtain ⟨a,b,c⟩ := launch p h inside
  obtain ⟨args,_⟩ := digit_args (h := h) shape fit fresh
  by_cases test : p.i < p.count
  · obtain ⟨ok,data,align,room⟩ := input test
    obtain ⟨s,run,st,read⟩ := digit_private ok data (show Stable h (snapshot h m) m from ⟨fresh,rfl⟩)
    have dst := (digit_args (h := h) shape fit st.1).2
    obtain ⟨n,write,fr,output⟩ :=
      putAll (i := 0) (k := Digit.words p.L) ok align room st.1 (by omega)
    have full : Runs p h m p.trace n := by
      have all := args.append (run.append (dst.append (read.append write)))
      simpa only [Lane.trace,Lane.prepare,Lane.final,List.append_assoc,List.cons_append,List.nil_append] using all
    refine ⟨n,replaySuccess full shape (digit_active ok rfl a b c) ?_,fr,?_⟩
    · have := digit_length (p := p) shape; omega
    · rw [output,st.2,Lane.result,ite_eq_left test]
  · refine ⟨m,replaySuccess args shape (digit_inactive shape (by omega) (by omega) rfl a b c)
      ?_,fresh,by rw [Lane.result,ite_eq_right test]⟩
    simp [Lane.args]; omega

#print axioms digit_success
end ExpLUT
