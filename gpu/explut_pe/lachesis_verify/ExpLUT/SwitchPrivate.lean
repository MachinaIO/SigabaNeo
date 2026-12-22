import ExpLUT.SwitchLoop

/-! The exact switch packet, launch, private byte map and ordered publication.
Each private write has a frame rule for all other 64-bit slots and the
whole global snapshot. The two four-byte zeroes are one cleared slot. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Switch

def Lane.batch (p : Lane) (fuel : Nat) : Batch :=
  ⟨kernel p.L,[Dense.pack [p.ring,p.src,p.dst,p.k],p.count],(p.count+31)/32,32,
    List.range ((p.count+31)/32*32),fuel⟩

def Lane.env (p : Lane) (h : Heap) := (p.batch 0).env h p.i
def Lane.init (p : Lane) (h : Heap) := (p.batch 0).init h
def Lane.out (p : Lane) := [denseArray p.dst (bytes p.L) p.count]
def Lane.write (p : Lane) (h : Heap) (k j : Nat) := Dense.ownsByte p.out p.count p.i (absAddr h k j)
def Lane.read (p : Lane) (h : Heap) (k j : Nat) := Dense.readsByte p.out p.count p.i (absAddr h k j)
def Lane.accept (p : Lane) (h : Heap) := Dense.checkEvent h 32 p.i (p.write h) (p.read h)

structure Runs (p : Lane) (h : Heap) (m : Bytes) (xs : List Access) (n : Bytes) : Prop where
  backed : ∀ x ∈ xs, x.backed (p.env h)
  publish : xs.foldlM (Checked.commit (p.accept h) (p.env h) (p.init h)) m = some n

def Stable (h : Heap) (u : ByteMemory) (m : Bytes) := Fresh m ∧ snapshot h m = u

def Lane.byte (p : Lane) (j : Nat) :=
  Loc.byte (if p.L = 4 then "__local_depot1" else "__local_depot15") (privatePlace 32 p.i) j

def Lane.chunk (p : Lane) (a k : Nat) := (List.range k).map (fun j => p.byte (a+j))

def Holds (p : Lane) (m : Bytes) (i v : Nat) := ∀ j < 8, m[p.byte (8*i+j)]? = some (byteOf v j)

def Put (p : Lane) (m n : Bytes) (i v : Nat) :=
  Holds p n i v ∧ ∀ j w, i ≠ j → Holds p m j w → Holds p n j w

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {i v : Nat}

end Switch
open Switch
variable {p : Lane} {h : Heap} {m n r : Bytes}

theorem Switch.Runs.nil (p : Lane) (h : Heap) (m : Bytes) : Runs p h m [] m :=
  ⟨by simp,rfl⟩

theorem Switch.Runs.append {xs ys} (f : Runs p h m xs n) (g : Runs p h n ys r) :
    Runs p h m (xs ++ ys) r := by
  refine ⟨?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (f.backed _) (g.backed _)
  · rw [List.foldlM_append,f.publish]
    exact g.publish

theorem Switch.Runs.one {x : Access} (back : x.backed (p.env h))
    (exec : Checked.commit (p.accept h) (p.env h) (p.init h) m x = some n) :
    Runs p h m [x] n :=
  ⟨fun _ hx => List.mem_singleton.mp hx ▸ back,by rw [List.foldlM_cons,exec]; rfl⟩

#print axioms Switch.Runs.nil
#print axioms Switch.Runs.append
#print axioms Switch.Runs.one

namespace Switch
variable {u : ByteMemory} {i : Nat}

private theorem atByte (p : Lane) (h : Heap) {a al : Nat}
    (ok : a < bytes p.L + 128) (aligned : 16 % al = 0) (offset : a % al = 0) :
    (p.env h).locate (.sp .local) al (depot+a) = some (p.byte a) := by
  change ((kernel p.L).vars 0).locate (p.i/32) (p.i%32) .local al (depot+a) = _
  simp [kernel,KDecoded.vars,Vars.locate,Lane.byte,privatePlace,
    ok,aligned,offset]

private theorem atChunk (p : Lane) (h : Heap) {a k : Nat} (ok : a+k ≤ bytes p.L + 128) :
    (List.range k).mapM (fun j => (p.env h).locate (.sp .local) 1 (depot+a+j)) =
    some (p.chunk a k) := by
  suffices aux : ∀ js : List Nat, (∀ j ∈ js, j < k) →
      js.mapM (fun j => (p.env h).locate (.sp .local) 1 (depot+a+j)) =
      some (js.map (fun j => p.byte (a+j))) from
    aux _ (fun _ hj => List.mem_range.mp hj)
  intro js
  induction js with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro small
    have := small j List.mem_cons_self
    rw [List.mapM_cons, Nat.add_assoc,
      atByte p h (by omega) (by decide) (Nat.mod_one _),
      ih (fun i hi => small i (List.mem_cons_of_mem _ hi))]
    rfl

private theorem pair (p : Lane) (h : Heap) {a k : Nat}
    (pos : 0 < k) (room : a+k+k ≤ bytes p.L+128)
    (align : a%(k*2) = 0) (fit : 16%(k*2) = 0) :
    (p.env h).elems (.sp .local) k 2 (depot+a) = some [p.chunk a k,p.chunk (a+k) k] := by
  simp only [Env.elems,atByte p h (by omega) fit align,show List.range 2 = [0,1] by rfl,
    List.mapM_cons,Nat.zero_mul,Nat.one_mul,Nat.add_zero,List.mapM_nil,
    atChunk p h (by omega : a+k ≤ bytes p.L+128)]
  have hh := atChunk p h room
  rw [← Nat.add_assoc] at hh
  rw [hh]
  rfl

private theorem word (p : Lane) (h : Heap) (room : i < words p.L+16) :
    (p.env h).elems (.sp .local) 8 1 (depot+8*i) = some [p.chunk (8*i) 8] := by
  have ok : 8*i+8 ≤ bytes p.L+128 := by unfold words at room; unfold bytes; omega
  simp only [Env.elems,atByte p h (by omega) (by decide : 16%(8*1) = 0) (by omega : 8*i%(8*1) = 0),
    show List.range 1 = [0] by rfl,List.mapM_cons,Nat.zero_mul,Nat.add_zero,
    List.mapM_nil,atChunk p h ok]
  rfl

private theorem checks (p : Lane) (h : Heap) (a k : Nat) :
    (p.chunk a k).all (Dense.checkByte h 32 p.i (p.write h)) = true ∧
    (p.chunk a k).all (Dense.checkLoad h 32 p.i (p.read h)) = true := by
  simp [Lane.chunk,Lane.byte,Dense.checkLoad,Dense.checkByte,privatePlace,List.all_eq_true]

private theorem push {a k : Nat} (st : Stable h u m) (v : Nat) :
    let n := writeLE m (p.chunk a k) v
    Stable h u n ∧ ∀ x, n[p.byte x]? =
      if a ≤ x ∧ x < a+k then some (byteOf v (x-a)) else m[p.byte x]? := by
  induction k generalizing m a v with
  | zero =>
    refine ⟨st,?_⟩
    intro x
    rw [ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    have chunk : p.chunk a (k+1) = p.byte a :: p.chunk (a+1) k := by
      rw [Lane.chunk,Lane.chunk,List.range_succ_eq_map,List.map_cons,List.map_map]
      simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
    have low : (⟨v%256,Nat.mod_lt _ (by decide)⟩ : Fin 256) = byteOf v 0 := by
      apply Fin.ext
      simp [byteOf,bits]
    let m' := m.insert (p.byte a) (byteOf v 0)
    have stable : Stable h u m' := by
      refine ⟨?_,?_⟩
      · intro name j
        simp [m',Lane.byte,privatePlace,Std.HashMap.getElem?_insert,st.1 name j]
      · rw [← st.2]
        funext x
        cases loc : location h x with
        | none => simp [snapshot,stored,loc]
        | some l =>
          obtain ⟨z,j,b,rfl,_⟩ := replay_location loc
          simp [snapshot,stored,loc,m',Lane.byte,Std.HashMap.getElem?_insert]
    obtain ⟨valid,atx⟩ := ih (a := a+1) stable (v/256)
    rw [chunk,writeLE,low]
    refine ⟨valid,?_⟩
    intro x
    rw [atx]
    split
    next hx =>
      rw [ite_eq_left (by omega),show x-a = x-(a+1)+1 by omega]
      congr 1
      apply Fin.ext
      change v/256 / 2^(8*(x-(a+1))) % 2^8 = v / 2^(8*(x-(a+1)+1)) % 2^8
      rw [Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.add_comm (8*(x-(a+1))),pow_add]
      rfl
    next hx =>
      by_cases he : a = x
      · subst x
        simp [m']
      · rw [ite_eq_right (by omega)]
        simp [m',Lane.byte,Std.HashMap.getElem?_insert,he]

private theorem putWord (st : Stable h u m) (v : Nat) :
    let n := writeLE m (p.chunk (8*i) 8) v
    Stable h u n ∧ Put p m n i v := by
  obtain ⟨valid,atx⟩ := push (p := p) (a := 8*i) (k := 8) st v
  refine ⟨valid,?_,?_⟩
  · intro j hj
    rw [atx,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro z w ne old j hj
    rw [atx,ite_eq_right (by omega),old j hj]


end Switch
open Switch

variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {i v w : Nat}

private theorem zeroAppend (a b : List Loc) (m : Bytes) :
    writeLE m (a ++ b) 0 = writeLE (writeLE m a 0) b 0 := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,writeLE,writeLE]
    exact ih _

theorem switch_clear (st : Stable h u m) (hi : i < Switch.words p.L) :
    ∃ n, Runs p h m (clearAt i) n ∧ Stable h u n ∧ Put p m n i 0 := by
  have room : 8*i+4+4 ≤ bytes p.L+128 := by
    unfold Switch.words at hi; unfold bytes; omega
  have loc := pair p h (by decide : 0 < 4) room (by omega) (by decide)
  have clean := putWord (p := p) (i := i) st 0
  refine ⟨_,Runs.one ⟨_,_,loc⟩ ?_,clean⟩
  have split : p.chunk (8*i) 8 = p.chunk (8*i) 4 ++ p.chunk (8*i+4) 4 := by
    change p.chunk (8*i) (4+4) = _
    rw [Lane.chunk,Lane.chunk,Lane.chunk,List.range_add,List.map_append,List.map_map]
    simp [Function.comp_def,Nat.add_assoc]
  rw [split,zeroAppend]
  simp [Checked.commit,Lane.accept,Access.record,pairLocations,loc,Dense.checkEvent,
    (checks p h (8*i) 4).1,(checks p h (8*i+4) 4).1,publish,event]

theorem switch_stash (st : Stable h u m) (hi : i+1 < Switch.words p.L+16) (even : i%2 = 0)
    (v w : Nat) :
    ∃ n r, Runs p h m [.localPair 8 (depot+8*i) v w] r ∧ Stable h u r ∧
      Put p m n i v ∧ Put p n r (i+1) w := by
  have room : 8*i+8+8 ≤ bytes p.L+128 := by
    unfold Switch.words at hi; unfold bytes; omega
  have loc := pair p h (by decide : 0 < 8) room (by omega) (by decide)
  obtain ⟨sm,a⟩ := putWord (p := p) (i := i) st v
  obtain ⟨sn,b⟩ := putWord (p := p) (i := i+1) sm w
  refine ⟨_,_,Runs.one ⟨_,_,loc⟩ ?_,sn,a,b⟩
  simp [Checked.commit,Lane.accept,Access.record,pairLocations,loc,Dense.checkEvent,
    (checks p h (8*i) 8).1,(checks p h (8*i+8) 8).1,publish,event,Nat.mul_succ]

theorem switch_save (st : Stable h u m) (hi : i < Switch.words p.L+16) (v : Nat) :
    ∃ n, Runs p h m [.localWord (depot+8*i) v] n ∧ Stable h u n ∧ Put p m n i v := by
  have loc := Switch.word p h hi
  refine ⟨_,Runs.one ⟨_,loc⟩ ?_,putWord st v⟩
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,
    (checks p h (8*i) 8).1,publish,event]

theorem switch_private_read (h : Heap) (hi : i < Switch.words p.L+16) (bound : v < B)
    (atSlot : Holds p m i v) :
    Runs p h m [.read (.sp .local) 8 (depot+8*i) v] m := by
  have loc := Switch.word p h hi
  have backed : readLE (p.init h) m (p.chunk (8*i) 8) = some v := by
    apply replay_read_bytes (k := 8) bound
    rw [Lane.chunk,List.map_map]
    apply List.map_congr_left
    intro j hj
    simp [getByte,atSlot j (List.mem_range.mp hj)]
  refine Runs.one ⟨bound,_,loc⟩ ?_
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,
    (checks p h (8*i) 8).2,publish,event,backed]

#print axioms switch_clear
#print axioms switch_stash
#print axioms switch_save
#print axioms switch_private_read
end ExpLUT
