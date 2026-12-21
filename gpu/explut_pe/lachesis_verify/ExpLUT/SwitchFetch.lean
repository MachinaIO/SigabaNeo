import ExpLUT.SwitchInputs

/-! Exact global inputs and local access order of the two schedules.
The input footprint consists of the low towers of the polynomial and
the modulus and root tables, all outside the output allocation. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Switch

def Lane.Apart (p : Lane) (a k : Nat) :=
  a+k ≤ p.dst ∨ p.dst+p.count*bytes p.L ≤ a

def WordAt (u : ByteMemory) (a v : Nat) := ∀ j < 8, u (a+j) = some (byteOf v j)

def Lane.rootAt (p : Lane) (j z : Nat) :=
  if z = 32 then p.ring + 1040*p.L + 16*j else p.ring + 16*p.L + 512*j + 16*z

structure Resident (p : Lane) (u : ByteMemory) : Prop where
  ring : p.ring % 8 = 0
  src : p.src % 8 = 0
  ringApart : p.Apart p.ring (1056*p.L)
  srcApart : p.Apart (p.src+p.offset) (128*p.L)
  modulus : ∀ j < p.L, WordAt u (p.ring+8*j) (p.q j)
  input : ∀ j < p.L, ∀ i < 16, WordAt u (p.src+p.offset+128*j+8*i) (p.x j i)
  root : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z) ((p.tower j).weight z)
  shoup : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z+8) ((p.tower j).pre z)

def globalInput : Input → Bool
  | .q => true
  | .source i => i < 16
  | .weight z | .pre z => z ≤ 32
  | .shuffled _ => false

def Lane.readAtInput (p : Lane) (j : Nat) (f : Input) : Access :=
  .read (.sp .global) 8 (address (p.ptr j f.base) (f.off p.L)) (f.value (p.tower j))

variable {p : Lane} {h : Heap} {m n : Bytes} {u : ByteMemory} {j : Nat}

private theorem globalMap (p : Lane) (h : Heap) (al a : Nat) :
    (p.env h).locate (.sp .global) al a = if a%al = 0 then location h a else none := by
  change ((p.batch 0).launch h).allocLoc al a = _
  simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]

private theorem fetch {a b k v : Nat} (ok : p.Ready) (st : Stable h u m)
    (aligned : a%8 = 0) (apart : p.Apart b k) (lo : b ≤ a) (hi : a+8 ≤ b+k)
    (bound : v < B) (data : WordAt u a v) :
    Runs p h m [.read (.sp .global) 8 a v] m := by
  rw [← st.2] at data
  obtain ⟨room,read⟩ := replay_read_span (k := 8) (p.batch 0) bound data
  have loc := replay_span (globalMap p h) room (by decide) aligned
  have pass : (span h a 8).all (Dense.checkByte h 32 p.i (p.read h)) = true := by
    apply replay_span_check room
    intro z q h1 h2
    simp [Lane.read,Dense.readsByte,ok.active,Lane.out]
    right
    unfold Dense.outside
    apply decide_eq_true
    rcases apart with left|right
    · left; change absAddr h z q < p.dst; omega
    · right; left; change p.dst+p.count*bytes p.L ≤ absAddr h z q; omega
  have accept : (span h a 8).all (Dense.checkLoad h 32 p.i (p.read h)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp [Dense.checkLoad,List.all_eq_true.mp pass x hx]
  refine Runs.one ⟨bound,_,loc⟩ ?_
  change readLE (p.init h) m _ = _ at read
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,
    accept,publish,event,read]

end Switch
open Switch

theorem switch_fetch {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {j : Nat}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) (f : Input) (valid : globalInput f) :
    Runs p h m [p.readAtInput j f] m := by
  have ring := ok.ring
  have src := ok.src
  have ar := data.ring
  have ax := data.src
  have off : p.offset % 8 = 0 := by
    simp [Lane.offset,bytes,Nat.mul_mod]
  unfold bytes at src
  unfold B at ring src
  have good := ok.good j hj
  have small : (p.tower j).q < B := by have := good.2.1; omega
  have root (z : Nat) (hz : z ≤ 32) :
      p.ring ≤ p.rootAt j z ∧ p.rootAt j z + 16 ≤ p.ring + 1056*p.L ∧
      p.rootAt j z % 8 = 0 := by
    unfold Lane.rootAt
    split <;> omega
  cases f with
  | shuffled => contradiction
  | q =>
    have eq : address (p.ptr j 187) 0 = p.ring+8*j := by
      simp [Lane.ptr,address,ofInt]; omega
    simp only [Lane.readAtInput,Input.base,Input.off,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega) small (data.modulus j hj)
  | source i =>
    have hi : i < 16 := of_decide_eq_true valid
    have eq : address (p.ptr j 184) (8*i-64) = p.src+p.offset+128*j+8*i := by
      simp [Lane.ptr,address,ofInt]; omega
    have sx := good.2.2.2.2 i hi
    simp only [Lane.readAtInput,Input.base,Input.off,eq]
    exact fetch ok st (by omega) data.srcApart (by omega) (by omega)
      (Nat.lt_trans sx small) (data.input j hj i hi)
  | weight z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address (p.ptr j (Input.base (.weight z))) (Input.off p.L (.weight z)) =
        p.rootAt j z := by
      simp [Input.base,Input.off,Lane.rootAt,Lane.ptr,address,ofInt]
      by_cases eq : z = 32 <;> simp [eq] <;> omega
    rw [Lane.readAtInput,eq]
    exact fetch ok st aligned data.ringApart lo (by omega)
      (Nat.lt_trans ((switch_bounds good).1 z).1 small) (data.root j hj z hz)
  | pre z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address (p.ptr j (Input.base (.pre z))) (Input.off p.L (.pre z)) =
        p.rootAt j z+8 := by
      simp [Input.base,Input.off,Lane.rootAt,Lane.ptr,address,ofInt]
      by_cases eq : z = 32 <;> simp [eq] <;> omega
    rw [Lane.readAtInput,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega)
      ((switch_bounds good).1 z).2 (data.shoup j hj z hz)

#print axioms switch_fetch
end ExpLUT
