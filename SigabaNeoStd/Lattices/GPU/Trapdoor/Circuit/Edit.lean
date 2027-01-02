import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Pass
import SigabaNeoStd.GPU.PTX.Block.Reported

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open PtxSym Store

variable {u : Buffers} {C : Context} {n w : ℕ}

/-- Byte observation commutes with updates even if a driver later masks out
the location. Non-numeric heap cells have the same default as readback. -/
def observe (M : Mem) : Bank := fun k j ↦ Bank.byte (M (.heap k j))

@[simp] theorem observe_memory (b : Bank) : observe b.memory = b := by
  funext k j
  exact Bank.byte_num _

theorem save_eq (x : Ram C) (r : C.Input) (M : Mem)
    (h : Ram.read x r = observe M) :
    view u ((freeze u x).bits r) = u.save M := by
  funext k j
  rw [view_freeze,h]; rfl

namespace Ram

def put (x : Ram C) (k b w : ℕ) (v : NatWire C) : Ram C := fun i j ↦
  if i = k ∧ b ≤ j ∧ j < b+w then byte v.wire (j-b) else x i j

def paint (x : Ram C) (k b w : ℕ) (sel : ℕ → Bool) (f : Runtime.Bus C) : Ram C := fun i j ↦
  if i = k ∧ b ≤ j ∧ sel ((j-b)/w) then byte (f ((j-b)/w)).wire ((j-b)%w) else x i j

theorem put_eq {x : Ram C} {r : C.Input} {M : Mem} (h : read x r = observe M)
    (k b w : ℕ) (v : NatWire C) :
    read (put x k b w v) r = observe (Block.Word.put M k b w (v.read r)) := by
  funext i j
  by_cases p : i = k ∧ b ≤ j ∧ j < b+w
  · apply Fin.ext
    simp only [read,put,observe,Block.Word.put,ite_eq_left p,byte_eq,Bank.byte,Lachesis.bits]
    exact (Nat.mod_mod _ 256).symm
  · exact (show read (put x k b w v) r i j = read x r i j by
      simp only [read,put,ite_eq_right p]).trans
      (by rw [h]; simp only [observe,Block.Word.put,ite_eq_right p])

theorem paint_eq {x : Ram C} {r : C.Input} {M : Mem} (h : read x r = observe M)
    (k b w : ℕ) (sel : ℕ → Bool) (v : Runtime.Bus C) :
    read (paint x k b w sel v) r =
      observe (Block.Word.paint M k b w sel (fun i ↦ (v i).read r)) := by
  funext i j
  by_cases p : i = k ∧ b ≤ j ∧ sel ((j-b)/w)
  · apply Fin.ext
    simp only [read,paint,observe,Block.Word.paint,ite_eq_left p,byte_eq,Bank.byte,Lachesis.bits]
    exact (Nat.mod_mod _ 256).symm
  · exact (show read (paint x k b w sel v) r i j = read x r i j by
      simp only [read,paint,ite_eq_right p]).trans
      (by rw [h]; simp only [observe,Block.Word.paint,ite_eq_right p])

theorem memory (x : Ram C) (r : C.Input) : read x r = observe (read x r).memory :=
  (observe_memory _).symm

/-- Bind the value before routing its bytes. The incoming frame can itself
be the result of earlier writes. -/
def storeWord (u : Buffers) (a : Frame u C) (k b w : ℕ) (v : NatWire C) : Frame u C :=
  a.share v.wire fun y z ↦ freeze u ((wires u y).put k b w (ofWord z))

theorem storeWord_eq {x : Ram C} {a : Frame u C} {r : C.Input}
    (h : view u (a.bits r) = view u ((freeze u x).bits r)) (k b w : ℕ) (v : NatWire C) :
    view u ((storeWord u a k b w v).bits r) =
      view u ((freeze u (x.put k b w v)).bits r) := by
  apply shared _ _ _ _ (fun z ↦ view u z = _)
  intro D d y z hy hz
  funext i j
  rw [view_freeze,view_freeze]
  split
  · rename_i hp
    by_cases p : i = k ∧ b ≤ j ∧ j < b+w
    · apply Fin.ext
      simp only [read,put,ite_eq_left p,ofWord,byte,Word.bits_slice,hz]
    · have eq := congrFun (congrFun ((read_wires u y d).trans ((congrArg (view u) hy).trans h)) i) j
      rw [view_freeze,ite_eq_left hp] at eq
      simpa only [read,put,ite_eq_right p] using eq
  · rfl

/-- Only selected public indices generate work. Each stored word is
computed once even when every byte is read from a separate output pin. -/
def slots (w : ℕ) (sel : ℕ → Bool) (f : Runtime.Bus C) (i : ℕ) : Word C (8*w) :=
  if sel i then (f i).low (8*w) else .constant _ 0

theorem slots_work (w : ℕ) (sel : ℕ → Bool) (f : Runtime.Bus C) (n : ℕ) :
    (Word.collectBlocks (slots w sel f) n).net.schedule.count =
      ∑ i ∈ Finset.range n, if sel i then (f i).wire.net.schedule.count else 0 := by
  rw [Word.collectBlocks_work]
  apply Finset.sum_congr rfl
  intro i _
  unfold slots
  split
  · exact Word.slice_work ..
  · exact Word.constant_work ..

def storeArray (u : Buffers) (x : Ram C) (k b w : ℕ) (sel : ℕ → Bool)
    (f : Runtime.Bus C) : Frame u C :=
  let n := (u.size k-b+w-1)/w
  (freeze u x).share (Word.collectBlocks (slots w sel f) n) fun y z ↦
    freeze u ((wires u y).paint k b w sel (Runtime.Network.lane w z))

theorem storeArray_eq (x : Ram C) (r : C.Input) (k b w : ℕ) (sel : ℕ → Bool)
    (f : Runtime.Bus C) (hw : 0 < w) :
    view u ((storeArray u x k b w sel f).bits r) =
      view u ((freeze u (x.paint k b w sel f)).bits r) := by
  apply shared _ _ _ _ (fun z ↦ view u z = _)
  intro D d y z hy hz
  funext i j
  rw [view_freeze,view_freeze]
  split
  · rename_i hp
    by_cases p : i = k ∧ b ≤ j ∧ sel ((j-b)/w)
    · have hj : j < u.size k := p.1 ▸ hp.2
      have lt : (j-b)/w < (u.size k-b+w-1)/w := by
        have bd := Nat.div_mul_le_self (j-b) w
        rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hw,Nat.succ_mul]
        omega
      have row : ((Runtime.Network.lane w z ((j-b)/w)).wire.bits d) =
          ((f ((j-b)/w)).low (8*w)).bits r := by
        change (z.slice (8*w*((j-b)/w)) (8*w)).bits d = _
        rw [Word.bits_slice,hz]
        simpa only [slots,ite_eq_left p.2.2,blockAt] using
          Word.blockAt_collect (slots w sel f) r _ lt
      apply Fin.ext
      have inside : 8*((j-b)%w)+8 ≤ 8*w := by have := Nat.mod_lt (j-b) hw; omega
      simp only [read,paint,ite_eq_left p,byte,Word.bits_slice,row,low]
      exact congrArg BitVec.toNat (BitVec.extractLsb'_extractLsb'_of_le inside)
    · have eq := congrFun (congrFun ((read_wires u y d).trans (congrArg (view u) hy)) i) j
      rw [view_freeze,ite_eq_left hp] at eq
      simpa only [read,paint,ite_eq_right p] using eq
  · rfl

end Ram

structure Write (C : Context) where
  slot : ℕ
  start : ℕ
  width : ℕ
  data : NatWire C

namespace Write

def edit (r : C.Input) (e : Write C) : Block.Word.Edit :=
  ⟨e.slot,e.start,e.width,e.data.read r⟩

def fixed (e : Block.Word.Edit) : Write C := ⟨e.slot,e.start,e.width,lit e.val⟩

@[simp] theorem fixed_eq (e : Block.Word.Edit) (r : C.Input) :
    edit r (fixed e) = e := by simp only [edit,fixed,read_lit]

def patch (x : Ram C) (es : List (Write C)) : Ram C :=
  es.foldl (fun b e ↦ b.put e.slot e.start e.width e.data) x

theorem patch_eq {x : Ram C} {r : C.Input} {M : Mem} (h : Ram.read x r = observe M)
    (es : List (Write C)) :
    Ram.read (patch x es) r = observe (Block.Word.patch M (es.map (edit r))) := by
  induction es generalizing x M with
  | nil => exact h
  | cons e es ih => exact ih (Ram.put_eq h e.slot e.start e.width e.data)

def scatter (x : Ram C) (n : ℕ) (f : ℕ → List (Write C)) :=
  patch x ((List.range n).flatMap f)

theorem scatter_eq {x : Ram C} {r : C.Input} {M : Mem} (h : Ram.read x r = observe M)
    (n : ℕ) {f : ℕ → List (Write C)} {g : ℕ → List Block.Word.Edit}
    (eq : ∀ i < n, (f i).map (edit r) = g i) :
    Ram.read (scatter x n f) r = observe (Block.Word.scatter M n g) := by
  rw [scatter,patch_eq h,Block.Word.scatter,List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro i hi
  exact eq i (List.mem_range.mp hi)

/-- Store the source words once, before projecting their individual bytes.
The low part holds the tail of the list so each concatenation only adds
the high pins of one operand. -/
private def payload : List (Write C) → NatWire C
  | [] => ofWord (.constant 0 0)
  | e::es => ofWord (e.data.wire.cat (payload es).wire)

private def route {D : Context} (z : Word D n) : List (Write C) → ℕ × List (Write D)
  | [] => (0,[])
  | e::es =>
    let (k,rest) := route z es
    (e.data.width+k,⟨e.slot,e.start,e.width,ofWord (z.slice k e.data.width)⟩::rest)

private theorem route_eq {D : Context} {z : Word D n} {r : C.Input} {d : D.Input}
    (es : List (Write C)) (h : (z.bits d).extractLsb' 0 (payload es).width =
      (payload es).wire.bits r) :
    (route z es).1 = (payload es).width ∧ ((route z es).2.map (edit d)) = es.map (edit r) := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    change (z.bits d).extractLsb' 0 (e.data.width+(payload es).width) =
      (e.data.wire.cat (payload es).wire).bits r at h
    rw [Word.bits_cat] at h
    have hi := congrArg (fun b ↦ b.extractLsb' (payload es).width e.data.width) h
    have lo := congrArg (fun b ↦ b.extractLsb' 0 (payload es).width) h
    simp only [BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_extractLsb'_of_le (by omega : (payload es).width+e.data.width ≤
        e.data.width+(payload es).width)] at hi
    simp only [BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_extractLsb'_of_le (by omega : 0+(payload es).width ≤
        e.data.width+(payload es).width)] at lo
    obtain ⟨len,eq⟩ := ih lo
    simp only [route,len,List.map_cons,eq,edit,read_ofWord,Word.bits_slice,hi]
    exact ⟨rfl,rfl⟩

private def commit (u : Buffers) (x : Ram C) (es : List (Write C)) :=
  (freeze u x).share (payload es).wire fun y z ↦
    freeze u (patch (wires u y) (route z es).2)

private theorem commit_eq {x : Ram C} {r : C.Input} {v : BitVec (Store.offset u 9)}
    (h : x.read r = view u v) (es : List (Write C)) :
    view u ((commit u x es).bits r) = view u ((freeze u (patch x es)).bits r) := by
  apply shared _ _ _ _ (fun a ↦ view u a = view u ((freeze u (patch x es)).bits r))
  intro D d y z hy hz
  have hw : (wires u y).read d = x.read r := by
    rw [read_wires,hy]
    funext k j
    rw [view_freeze]
    split
    · rfl
    · rename_i hn; rw [h,view,ite_eq_right hn]
  have eq := (route_eq (z:=z) (r:=r) (d:=d) es (by rw [BitVec.extractLsb'_eq_self,hz])).2
  rw [save_eq _ _ _ (patch_eq (hw.trans (Ram.memory x r)) _),
    save_eq _ _ _ (patch_eq (Ram.memory x r) es),eq]

/-- Bind computed write values once per row, then route the bytes and
apply any final writes (such as the status) in program order. -/
def store (u : Buffers) (x : Ram C) (n : ℕ) (f : ℕ → List (Write C))
    (last : List (Write C) := []) :=
  commit u x (((List.range n).flatMap f) ++ last)

theorem store_eq {x : Ram C} {r : C.Input} {v : BitVec (Store.offset u 9)}
    (h : x.read r = view u v) (n : ℕ) (f : ℕ → List (Write C)) (last : List (Write C)) :
    view u ((store u x n f last).bits r) =
      view u ((freeze u (patch (scatter x n f) last)).bits r) := by
  rw [store,commit_eq h,patch,List.foldl_append]
  rfl

end Write

/-- One comparison and selector per item. The accumulator is bound before
it feeds both gates. -/
def larger (a b : NatWire C) : NatWire C :=
  a.share b fun x y ↦ mux (x.lt y) y x

@[simp] theorem larger_eq (a b : NatWire C) (r : C.Input) :
    (larger a b).read r = max (a.read r) (b.read r) := by
  apply read_share
  intro D s x y hx hy
  simp only [read_mux,test_lt,hx,hy,decide_eq_true_eq]
  split <;> omega

def worst (seed : NatWire C) (report : Runtime.Bus C) : ℕ → NatWire C
  | 0 => seed
  | n+1 => larger (worst seed report n) (report n)

theorem worst_eq (seed : NatWire C) (report : Runtime.Bus C) (n : ℕ) (r : C.Input) :
    (worst seed report n).read r =
      Block.Word.worst (seed.read r) n (fun i ↦ (report i).read r) := by
  unfold Block.Word.worst
  induction n with
  | zero => simp [worst]
  | succ n ih =>
    rw [worst,larger_eq,ih,Finset.range_add_one,Finset.sup_insert]
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
