import ExpLUT.DigitInputs

/-! Exact global inputs and local access order of the two schedules.
The input footprint consists of one source tower and
the modulus and root tables, all outside the output allocation. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Input)

def Lane.Apart (p : Lane) (a k : Nat) :=
  a+k ≤ p.dst ∨ p.dst+p.count*bytes p.L ≤ a

def WordAt (u : ByteMemory) (a v : Nat) := ∀ j < 8, u (a+j) = some (byteOf v j)

def Lane.rootAt (p : Lane) (j z : Nat) :=
  p.ring + 16*p.L + 512*j + 16*z

structure Resident (p : Lane) (u : ByteMemory) : Prop where
  ring : p.ring % 8 = 0
  src : p.origin % 8 = 0
  ringApart : p.Apart p.ring (528*p.L)
  srcApart : p.Apart p.origin 128
  modulus : ∀ j < p.L, WordAt u (p.ring+8*j) (p.q j)
  input : ∀ i < 16, WordAt u (p.origin+8*i) (p.x i)
  root : ∀ j < p.L, ∀ z < 16, WordAt u (p.rootAt j z) ((p.tower j).weight z)
  shoup : ∀ j < p.L, ∀ z < 16, WordAt u (p.rootAt j z+8) ((p.tower j).pre z)

def globalInput : Input → Bool
  | .q => true
  | .source _ => false
  | .weight z | .pre z => z < 16
  | .shuffled _ => false

def Lane.readAtInput (p : Lane) (j : Nat) (f : Input) : Access :=
  .read (space f) 8 (address (p.ptr j (base p.L f)) (disp p.L f)) (f.value (p.tower j))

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

end Digit
open Digit
open Switch (Input)

theorem digit_fetch {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {j : Nat}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) (f : Input) (valid : globalInput f) :
    Runs p h m [p.readAtInput j f] m := by
  have ring := ok.ring
  have ar := data.ring
  unfold B at ring
  have good := digit_good ok hj
  have small : (p.tower j).q < B := by have := good.2.1; omega
  have root (z : Nat) (hz : z < 16) :
      p.ring ≤ p.rootAt j z ∧ p.rootAt j z + 16 ≤ p.ring + 528*p.L ∧
      p.rootAt j z % 8 = 0 := by
    unfold Lane.rootAt
    omega
  cases f with
  | shuffled => contradiction
  | q =>
    have big : 339 ≤ first p.L := by
      unfold first copyReg Digit.words Switch.words
      rcases ok.shape with hl|hl <;> rw [hl] <;> decide
    have eq : address (p.ptr j (first p.L-1)) 0 = p.ring+8*j := by
      simp [Lane.ptr,address,ofInt,show first p.L-1 ≠ 7 by omega,show first p.L-1 ≠ 9 by omega,
        show first p.L-1 ≠ 16 by omega]; omega
    simp only [Lane.readAtInput,base,Digit.disp,Input.off,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega) small (data.modulus j hj)
  | source => contradiction
  | weight z =>
    have hz : z < 16 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address (p.ptr j (base p.L (.weight z))) (disp p.L (.weight z)) =
        p.rootAt j z := by
      simp [base,Digit.disp,Input.off,Lane.rootAt,Lane.ptr,address,ofInt]
      split <;> omega
    rw [Lane.readAtInput,eq]
    exact fetch ok st aligned data.ringApart lo (by omega)
      (Nat.lt_trans ((switch_bounds good).1 z).1 small) (data.root j hj z hz)
  | pre z =>
    have hz : z < 16 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address (p.ptr j (base p.L (.pre z))) (disp p.L (.pre z)) =
        p.rootAt j z+8 := by
      simp [base,Digit.disp,Input.off,Lane.rootAt,Lane.ptr,address,ofInt]
      split <;> omega
    rw [Lane.readAtInput,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega)
      ((switch_bounds good).1 z).2 (data.shoup j hj z hz)

theorem digit_source {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {i : Nat}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) (hi : i < 16) :
    Runs p h m [.read (.sp .global) 8 (p.origin+8*i) (p.x i)] m := by
  have a := data.src
  have bound := ok.canonical i hi
  have q := ok.modulus _ (digit_sizes ok).2.2.2.1
  exact fetch ok st (by omega) data.srcApart (by omega) (by omega) (by unfold B; omega) (data.input i hi)

#print axioms digit_source
#print axioms digit_fetch
end ExpLUT
