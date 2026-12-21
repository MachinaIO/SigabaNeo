import ExpLUT.MulPrivate

/-! Read-only table footprint of the inverse product loop. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace MulTail
open Switch (bytes Input)
open ProductNTT

def Lane.Apart (p : Lane) (a k : Nat) :=
  a+k ≤ p.dst ∨ p.dst+p.count*bytes p.L ≤ a

def WordAt (u : ByteMemory) (a v : Nat) := ∀ j < 8, u (a+j) = some (byteOf v j)

def Lane.rootAt (p : Lane) (j z : Nat) :=
  if z = 32 then p.ring + 1040*p.L + 16*j else p.ring + 16*p.L + 512*j + 16*z

structure Resident (p : Lane) (u : ByteMemory) : Prop where
  ring : p.ring % 8 = 0
  ringApart : p.Apart p.ring (1056*p.L)
  modulus : ∀ j < p.L, WordAt u (p.ring+8*j) (p.q j)
  root : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z) ((p.tower j).weight z)
  shoup : ∀ j < p.L, ∀ z ≤ 32, WordAt u (p.rootAt j z+8) ((p.tower j).pre z)

def globalInput : Input → Bool
  | .q => true
  | .source _ => false
  | .weight z | .pre z => z ≤ 32
  | .shuffled _ => false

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
  have pass : (Replay.span h a 8).all (Dense.checkByte h 32 p.i (p.read h)) = true := by
    apply replay_span_check room
    intro z q h1 h2
    simp [Lane.read,Dense.readsByte,ok.active,Lane.out]
    right
    unfold Dense.outside
    apply decide_eq_true
    rcases apart with left|right
    · left; change absAddr h z q < p.dst; omega
    · right; left; change p.dst+p.count*bytes p.L ≤ absAddr h z q; omega
  have accept : (Replay.span h a 8).all (Dense.checkLoad h 32 p.i (p.read h)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp [Dense.checkLoad,List.all_eq_true.mp pass x hx]
  refine Runs.one ⟨bound,_,loc⟩ ?_
  change readLE (p.init h) m _ = _ at read
  simp [Checked.commit,Lane.accept,Access.record,locations,loc,Dense.checkEvent,
    accept,publish,event,read]

end MulTail
open MulTail
open Switch (Input)
open ProductNTT

theorem mul_fetch {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {j : Nat}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) (f : Input) (valid : globalInput f) :
    Runs p h m [access (p.params j) (p.tower j) p.L f] m := by
  have ring := ok.table
  have ar := data.ring
  unfold B at ring
  have size := ok.shape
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
    have eq : address ((p.params j).atPtr .q) 0 = p.ring+8*j := by
      simp [Lane.params,Params.atPtr,address,ofInt]; omega
    simp only [ProductNTT.access,space,specBase,ProductNTT.disp,Input.off,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega) small (data.modulus j hj)
  | source => contradiction
  | weight z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address ((p.params j).atPtr (specBase (.weight z))) (Input.off p.L (.weight z)) =
        p.rootAt j z := by
      simp [specBase,Input.off,Lane.rootAt,Lane.params,address,ofInt]
      by_cases eq : z = 32 <;> simp [eq,Params.atPtr] <;> omega
    simp only [ProductNTT.access,ProductNTT.disp,space,eq]
    exact fetch ok st aligned data.ringApart lo (by omega)
      (Nat.lt_trans ((switch_bounds good).1 z).1 small) (data.root j hj z hz)
  | pre z =>
    have hz : z ≤ 32 := of_decide_eq_true valid
    obtain ⟨lo,hi,aligned⟩ := root z hz
    have eq : address ((p.params j).atPtr (specBase (.pre z))) (Input.off p.L (.pre z)) =
        p.rootAt j z+8 := by
      simp [specBase,Input.off,Lane.rootAt,Lane.params,address,ofInt]
      by_cases eq : z = 32 <;> simp [eq,Params.atPtr] <;> omega
    simp only [ProductNTT.access,ProductNTT.disp,space,eq]
    exact fetch ok st (by omega) data.ringApart (by omega) (by omega)
      ((switch_bounds good).1 z).2 (data.shoup j hj z hz)

theorem MulTail.table_read {p : Lane} {h : Heap} {u : ByteMemory} {m : Bytes} {a b k v : Nat} (ok : p.Ready) (st : Stable h u m)
    (aligned : a%8 = 0) (apart : p.Apart b k) (lo : b ≤ a) (hi : a+8 ≤ b+k)
    (bound : v < B) (data : WordAt u a v) :
    Runs p h m [.read (.sp .global) 8 a v] m :=
  MulTail.fetch ok st aligned apart lo hi bound data

#print axioms MulTail.table_read
#print axioms mul_fetch
end ExpLUT
