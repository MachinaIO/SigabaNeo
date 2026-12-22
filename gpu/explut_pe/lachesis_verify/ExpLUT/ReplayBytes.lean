import ExpLUT.ProgressReplay

/-! Absolute addresses and little-endian values on the real multi-allocation
heap. No contiguity of allocation indices, initialization of output bytes,
or injectivity hypothesis on an external address map is required. -/

namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Replay

def Fresh (m : Bytes) := ∀ name j, m[Loc.byte name none j]? = none

def CoveredBytes (h : Heap) (a k : Nat) := ∀ j < k, (location h (a+j)).isSome

def cell (h : Heap) (a : Nat) := (location h a).getD (.heap 0 0)

def span (h : Heap) (a k : Nat) :=
  (List.range k).map fun j => cell h (a+j)

def storeAt (u : ByteMemory) (a k v : Nat) : ByteMemory := fun x =>
  if a ≤ x ∧ x < a+k then some (byteOf v (x-a)) else u x

end Replay

variable {h : Heap} {a k x : Nat} {l : Loc} {m : Bytes}

theorem replay_location (loc : location h a = some l) :
    ∃ i j b, l = .heap i j ∧ h[i]? = some b ∧ j < b.size ∧ b.base+j = a := by
  simp only [location,KLaunch.allocLoc,Nat.mod_one,ite_true] at loc
  obtain ⟨pre,⟨b,i⟩,post,eq,got,_⟩ := List.findSome?_eq_some_iff.mp loc
  have hi : h[i]? = some b :=
    List.mem_zipIdx_iff_getElem?.mp (show (b,i) ∈ h.zipIdx by rw [eq]; simp)
  dsimp only at got
  split at got
  next inRange =>
    cases got
    exact ⟨i,_,b,rfl,hi,by omega,by omega⟩
  · contradiction

#print axioms replay_location

private theorem sameLocation (one : location h a = some l) (two : location h x = some l) :
    a = x := by
  obtain ⟨i,j,b,rfl,hb,_,rfl⟩ := replay_location one
  obtain ⟨i',j',b',eq,hb',_,rfl⟩ := replay_location two
  cases eq
  have := Option.some.inj (hb.symm.trans hb')
  subst b'
  rfl

private theorem found (ok : (location h a).isSome) : location h a = some (cell h a) := by
  cases e : location h a <;> simp [e,cell] at *

private theorem first (ok : CoveredBytes h a (k+1)) : location h a = some (cell h a) :=
  found (ok 0 (by omega))

private theorem rest (ok : CoveredBytes h a (k+1)) : CoveredBytes h (a+1) k := by
  intro j hj
  rw [show a+1+j = a+(j+1) by omega]
  exact ok (j+1) (by omega)

private theorem span_succ (h : Heap) (a k : Nat) :
    span h a (k+1) = cell h a :: span h (a+1) k := by
  rw [span,span,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def, Nat.add_assoc,Nat.add_comm 1]

private theorem mapBytes {α β} {f : α → Option β} {g : α → β} {xs : List α}
    (ok : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ok x List.mem_cons_self,ih (fun y hy => ok _ (List.mem_cons_of_mem x hy))]
    rfl

theorem replay_span {e : E} (map : ∀ al n,
    e.locate (.sp .global) al n = if n % al = 0 then location h n else none)
    (ok : CoveredBytes h a k) (pos : 0 < k) (align : a % k = 0) :
    e.elems (.sp .global) k 1 a = some [span h a k] := by
  have at0 : (location h a).isSome = true := ok 0 pos
  have bytes : (List.range k).mapM (fun j => e.locate (.sp .global) 1 (a+j)) =
      some (span h a k) := by
    apply mapBytes
    intro j hj
    rw [map,ite_eq_left (Nat.mod_one _)]
    exact found (ok j (List.mem_range.mp hj))
  simp only [Env.elems,Nat.mul_one,map,align,ite_true,at0,guard,
    show List.range 1 = [0] by rfl,List.mapM_cons,Nat.zero_mul,Nat.add_zero,List.mapM_nil,Nat.mod_one]
  simp only [map,Nat.mod_one,ite_true] at bytes
  rw [bytes]
  rfl

#print axioms replay_span

theorem replay_span_check {d i : Nat} {allow : Nat → Nat → Bool}
    (ok : CoveredBytes h a k)
    (accept : ∀ p j, a ≤ absAddr h p j → absAddr h p j < a+k → allow p j = true) :
    (span h a k).all (Dense.checkByte h d i allow) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  replace hj := List.mem_range.mp hj
  obtain ⟨p,z,b,eq,atp,size,addr⟩ := replay_location (found (ok j hj))
  have ha : absAddr h p z = a+j := by simp [absAddr,atp,addr]
  rw [eq]
  simp [Dense.checkByte,atp,size,accept p z (by omega) (by omega)]

#print axioms replay_span_check

private theorem lowByte (v : Nat) :
    (⟨v % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = byteOf v 0 := by
  apply Fin.ext
  simp [byteOf,bits]

private theorem byteSucc (v j : Nat) : byteOf v (j+1) = byteOf (v/256) j := by
  apply Fin.ext
  change v / 2^(8*(j+1)) % 2^8 = v / 256 / 2^(8*j) % 2^8
  rw [Nat.div_div_eq_div_mul,Nat.mul_succ, Nat.add_comm (8*j),pow_add]
  rfl

theorem replay_read_bytes {init v} {ls : List Loc} (bound : v < 2^(8*k))
    (each : ls.map (getByte init m) =
      (List.range k).map (fun j => some (byteOf v j).val)) :
    readLE init m ls = some v := by
  induction k generalizing ls v with
  | zero =>
    simp at each bound
    subst ls
    simp [readLE,bound]
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map] at each
    cases ls with
    | nil => contradiction
    | cons z ls =>
      rw [List.map_cons,List.cons.injEq] at each
      have lt : v / 256 < 2^(8*k) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.mul_succ,pow_add] at bound
        exact bound
      have tail := ih (ls := ls) lt (by simpa [Function.comp_def,byteSucc] using each.2)
      rw [readLE,each.1,tail,← lowByte]
      change some (v%256 + 256*(v/256)) = some v
      rw [Nat.mod_add_div]

#print axioms replay_read_bytes

private theorem getAbsolute (b : Batch) (ok : location h a = some l) :
    getByte (b.init h) m l = (snapshot h m a).map Fin.val := by
  obtain ⟨p,j,c,rfl,hc,_,_⟩ := replay_location ok
  simp only [snapshot,stored,ok,Option.bind_eq_bind,Option.bind_some,getByte]
  change (match m[Loc.heap p j]? with
          | some w => some w.val
          | none => match (match h[p]?.bind (·.init j) with
                            | some n => Val.num n.val
                            | none => Val.leftover) with
                    | .num n => if n < 256 then some n else none
                    | _ => none) = _
  cases hm : m[Loc.heap p j]? <;> cases hy : h[p]?.bind (·.init j) <;> simp

theorem replay_read_span (b : Batch) {v : Nat} (bound : v < 2^(8*k))
    (bytes : ∀ j < k, snapshot h m (a+j) = some (byteOf v j)) :
    CoveredBytes h a k ∧ readLE (b.init h) m (span h a k) = some v := by
  have ok : CoveredBytes h a k := by
    intro j hj
    cases eq : location h (a+j)
    · have := bytes j hj
      simp [snapshot,stored,eq] at this
    · rfl
  refine ⟨ok,replay_read_bytes bound ?_⟩
  rw [span,List.map_map]
  apply List.map_congr_left
  intro j hj
  replace hj := List.mem_range.mp hj
  exact (getAbsolute b (found (ok j hj))).trans (by rw [bytes j hj]; rfl)

#print axioms replay_read_span

private theorem insertAbsolute (v : Fin 256) (loc : location h a = some l) :
    stored h (m.insert l v) x = if a = x then some v else stored h m x := by
  by_cases eq : a = x
  · subst x
    simp [stored,loc]
  rw [ite_eq_right eq]
  cases hx : location h x with
  | none => simp [stored,hx]
  | some y =>
    have ne : l ≠ y := by rintro rfl; exact eq (sameLocation loc hx)
    simp [stored,hx,Std.HashMap.getElem?_insert,ne]

theorem replay_write_span (ok : CoveredBytes h a k) (fresh : Fresh m) (v : Nat) :
    let n := writeLE m (span h a k) v
    Fresh n ∧ stored h n = storeAt (stored h m) a k v ∧
    snapshot h n = storeAt (snapshot h m) a k v := by
  have aux : Fresh (writeLE m (span h a k) v) ∧
      stored h (writeLE m (span h a k) v) = storeAt (stored h m) a k v := by
    induction k generalizing a m v with
    | zero =>
      refine ⟨fresh,?_⟩
      funext x
      simp [span,writeLE,storeAt]
    | succ k ih =>
      rw [span_succ,writeLE,lowByte]
      let u := m.insert (cell h a) (byteOf v 0)
      have fresh' : Fresh u := by
        intro name j
        obtain ⟨p,z,_,eq,_⟩ := replay_location (first ok)
        simp [u,eq,Std.HashMap.getElem?_insert,fresh name j]
      obtain ⟨fr,st⟩ := ih (rest ok) fresh' (v/256)
      refine ⟨fr,?_⟩
      change stored h (writeLE u _ _) = _
      rw [st]
      funext x
      rw [storeAt,storeAt]
      split
      next hx =>
        rw [ite_eq_left (by omega),show x-a = x-(a+1)+1 by omega,byteSucc]
      next hx =>
        rw [show stored h u x = _ from insertAbsolute (m := m) (byteOf v 0) (first ok)]
        split
        next eq => subst x; simp
        next ne => rw [ite_eq_right (by omega)]
  refine ⟨aux.1,aux.2,?_⟩
  funext x
  simp only [snapshot,aux.2,storeAt]
  split <;> rfl

#print axioms replay_write_span

theorem replay_wait (h : Heap) (m : Bytes) :
    Fresh (heapOnly m) ∧ stored h (heapOnly m) = stored h m ∧
    snapshot h (heapOnly m) = snapshot h m := by
  have st : stored h (heapOnly m) = stored h m := by
    funext x
    cases hx : location h x with
    | none => simp [stored,hx]
    | some l =>
      obtain ⟨i,j,_,rfl,_⟩ := replay_location hx
      simp [stored,hx,heapOnly,Std.HashMap.getElem?_filter,Std.HashMap.getKey_eq]
      cases m[Loc.heap i j]? <;> rfl
  refine ⟨?_,st,by funext x; simp only [snapshot,st]⟩
  intro name j
  simp [heapOnly,Std.HashMap.getElem?_filter,Std.HashMap.getKey_eq]

#print axioms replay_wait

end ExpLUT
