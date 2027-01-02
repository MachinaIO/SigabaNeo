import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Butterfly
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Tile.Run

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.RowSpec
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform Store Runtime.Network Transform.Tile

local notation "L" => (2^32 : ℕ)
variable (q : RowSpec) {C : Context} {u : Buffers}

def mul32 (x : Ram C) (a : NatWire C) (i : ℕ) :=
  Modular.product32 q.p a (q.root x i) (q.root x (q.n+i))

def scale32 (x : Ram C) (a : NatWire C) :=
  Modular.product32 q.p a (q.root x (2*q.n)) (q.root x (2*q.n+1))

@[simp] theorem mul32_eq (x : Ram C) (a : NatWire C) (i : ℕ) (r : C.Input) :
    (q.mul32 x a i).read r = times32 (q.data (x.read r)) q.n (a.read r) i := by
  simp only [mul32,Modular.product32_eq,root_eq]
  rfl

@[simp] theorem scale32_eq (x : Ram C) (a : NatWire C) (r : C.Input) :
    (q.scale32 x a).read r = scaled (q.data (x.read r)) q.n (a.read r) := by
  simp only [scale32,Modular.product32_eq,root_eq]
  rfl

def butterfly32 (u : Buffers) (x : Frame u C) (j : ℕ) (a b : NatWire C) :=
  let p := q.p%L
  let z := if q.inv then q.mul32 (wires u x) b (2*j) else b
  x.shareThree a.wire z.wire fun y t v ↦
    let l := ofWord t
    let h := ofWord v
    let sum := (Modular.correct p ((h.add l).clip 32)).clip 32
    let sub := Modular.subWord L p l h
    let diff := if q.inv then sub else q.mul32 (wires u y) sub (2*j)
    (sum.low 32).cat (diff.low 32)

def packed (z : ℕ × ℕ) := pairBits 32 z.1 z.2

private theorem packed_eq (d : Transform.Row) (n : ℕ) (inv : Bool) (j a b : ℕ) :
    let z := if inv then times32 d n b (2*j) else b
    let diff := sub32 (d.p%L) a z
    pairBits 32 (sum32 (d.p%L) a z) (if inv then diff else times32 d n diff (2*j)) =
      packed (Tile.combine d n inv j a b) := by
  cases inv <;> simp only [Tile.combine,packed,Bool.false_eq_true,ite_false,ite_true]

theorem butterfly32_eq (x : Frame u C) (j : ℕ) (a b : NatWire C) (r : C.Input) :
    (q.butterfly32 u x j a b).bits r =
      packed (Tile.combine (q.data (view u (x.bits r))) q.n q.inv j (a.read r) (b.read r)) := by
  apply Word.shareThree_eq
  intro D s y t v hy ht hv
  have hl : (ofWord t).read s = a.read r := congrArg BitVec.toNat ht
  have hh : (ofWord v).read s =
      (if q.inv then q.mul32 (wires u x) b (2*j) else b).read r := congrArg BitVec.toNat hv
  simp only [Word.bits_cat,bits_low,apply_ite (fun w : NatWire D ↦ w.read s),read_clip,
    Modular.correct_eq,read_add,mul32_eq,Modular.subWord_eq,hl,hh,
    apply_ite (fun w : NatWire C ↦ w.read r),read_wires,hy]
  exact packed_eq (q.data (view u (x.bits r))) q.n q.inv j (a.read r) (b.read r)

private theorem unpack {r : C.Input} {z : Word C (32+32)} {d : Transform.Row}
    {n j a b : ℕ} {inv : Bool} (h : z.bits r = packed (Tile.combine d n inv j a b)) :
    (side 32 z false).read r = (Tile.combine d n inv j a b).1 ∧
    (side 32 z true).read r = (Tile.combine d n inv j a b).2 := by
  obtain ⟨l,t⟩ := Word.split_bits (m:=32) (n:=32) h
  constructor
  · apply Word.scalar l
    cases inv <;> exact Nat.mod_lt _ (by decide : 0 < L)
  · apply Word.scalar t
    cases inv <;> exact Nat.mod_lt _ (by decide : 0 < L)

/-- In a radix-four group the two first-level pairs feed two different
second-level butterflies. Give each intermediate pair its own pins. -/
def radix4 (u : Buffers) (x : Frame u C) (s : ℕ) (v : Runtime.Bus C) (g : ℕ) :=
  let i := slot s 4 g
  let j := fun k a ↦ twiddle q.n.log2 (s+k) (i a)
  let b := fun k a c ↦ q.butterfly32 u x (j k a) (v (i a)) (v (i c))
  let l := if q.inv then b 1 0 1 else b 2 0 2
  let h := if q.inv then b 1 2 3 else b 2 1 3
  x.shareThree l h fun y a t ↦
    let f := fun r w ↦ q.butterfly32 u y r (side 32 a w) (side 32 t w)
    let p := if q.inv then f (j 2 0) false else f (j 1 0) false
    let z := if q.inv then f (j 2 1) true else f (j 1 2) true
    p.cat z

def fourAt (inv : Bool) (z : Word C (64+64)) (k : ℕ) :=
  let a := Word.upper 64 64 z
  let b := Word.lower 64 64 z
  if k = 0 then side 32 a false
  else if k = 1 then (if inv then side 32 b false else side 32 a true)
  else if k = 2 then (if inv then side 32 a true else side 32 b false)
  else side 32 b true

private def radixBits (d : Transform.Row) (n : ℕ) (inv : Bool) (s : ℕ) (v : ℕ → ℕ) (g : ℕ) :=
  let i := slot s 4 g
  let f := fun j a ↦ Tile.combine d n inv (twiddle n.log2 (s+j) (i a))
  let a := if inv then f 1 0 (v (i 0)) (v (i 1)) else f 2 0 (v (i 0)) (v (i 2))
  let b := if inv then f 1 2 (v (i 2)) (v (i 3)) else f 2 1 (v (i 1)) (v (i 3))
  let p := if inv then f 2 0 a.1 b.1 else f 1 0 a.1 b.1
  let t := if inv then f 2 1 a.2 b.2 else f 1 2 a.2 b.2
  packed p ++ packed t

private theorem radix4_eq (x : Frame u C) (r : C.Input) (s : ℕ) (v : Runtime.Bus C)
    (vals : ℕ → ℕ) (g : ℕ)
    (hv : ∀ k < 4, (v (slot s 4 g k)).read r = vals (slot s 4 g k)) :
    (q.radix4 u x s v g).bits r = radixBits (q.data (view u (x.bits r))) q.n q.inv s vals g := by
  apply Word.shareThree_eq
  intro D t y a b hy ha hb
  cases e : q.inv <;>
    simp only [e,Bool.false_eq_true,ite_false,ite_true,butterfly32_eq,hv 0 (by decide),
      hv 1 (by decide),hv 2 (by decide),hv 3 (by decide)] at ha hb <;>
    simp only [e,Bool.false_eq_true,ite_false,ite_true,Word.bits_cat,butterfly32_eq,
      (unpack ha).1,(unpack ha).2,(unpack hb).1,(unpack hb).2,hy,radixBits]

private theorem fourAt_eq {z : Word C (64+64)} {r : C.Input} {d : Transform.Row}
    {n s g : ℕ} {inv : Bool} {v : ℕ → ℕ}
    (h : z.bits r = radixBits d n inv s v g) (k : ℕ) :
    (fourAt inv z k).read r = Tile.four d n inv s v g k := by
  cases inv <;> simp only [radixBits,Bool.false_eq_true,ite_false,ite_true] at h <;>
    obtain ⟨a,b⟩ := Word.split_bits (m:=64) (n:=64) h <;>
    simp only [fourAt,apply_ite (fun w : NatWire C ↦ w.read r),
      Bool.false_eq_true,ite_false,ite_true,(unpack a).1,(unpack a).2,
      (unpack b).1,(unpack b).2,Tile.four]

def tilePass (u : Buffers) (x : Frame u C) (s j : ℕ) (v : Runtime.Bus C) :=
  if j = 1 then
    q.spread (q.n/2) (fun g ↦
      let i := slot s 2 g
      q.butterfly32 u x (twiddle q.n.log2 (s+1) (i 0)) (v (i 0)) (v (i 1)))
      (owner s 2) fun z i ↦ side 32 z (decide (rankIn s 2 i ≠ 0))
  else
    q.spread (q.n/4) (q.radix4 u x s v) (owner s 4)
      fun z i ↦ fourAt q.inv z (rankIn s 4 i)

theorem tilePass_eq (pow : q.n = 2^q.n.log2) (hw : q.w = 4) (x : Frame u C) (r : C.Input)
    (s j : ℕ) (width : j = 1 ∨ j = 2) (room : s+j ≤ q.n.log2)
    (v : Runtime.Bus C) (vals : ℕ → ℕ) (prev : ∀ k < q.n, (v k).read r = vals k)
    (i : ℕ) (hi : i < q.n) :
    extracts q.w ((q.tilePass u x s j v).bits r) i =
      Tile.pass (q.data (view u (x.bits r))) q.n q.inv s j vals i := by
  have slots := groups pow room
  have ok (k : ℕ) (hk : k < 2^j) := prev _ (slots.inside (slots.owner_lt hi) hk)
  have small := Tile.pass_small (q.data (view u (x.bits r))) q.n q.inv s j vals i
  rcases width with rfl | rfl
  · rw [show (2:ℕ)^1 = 2 by decide] at slots ok
    rw [tilePass,ite_eq_left rfl]
    apply q.spread_eq _ _ _ _ i hi (slots.owner_lt hi)
    intro D t z hz
    rw [butterfly32_eq,ok 0 (by decide),ok 1 (by decide)] at hz
    obtain ⟨a,b⟩ := unpack hz
    have he : (side 32 z (decide (rankIn s 2 i ≠ 0))).read t =
        Tile.pass (q.data (view u (x.bits r))) q.n q.inv s 1 vals i := by
      by_cases h : rankIn s 2 i = 0 <;> simp only [Tile.pass,Tile.two,h,↓reduceIte,
        ne_eq,not_true_eq_false,not_false_eq_true,decide_false,decide_true,a,b]
    rw [he,hw]
    exact Nat.mod_eq_of_lt small
  · rw [show (2:ℕ)^2 = 4 by decide] at slots ok
    rw [tilePass,ite_eq_right (by decide)]
    apply q.spread_eq _ _ _ _ i hi (slots.owner_lt hi)
    intro D t z hz
    rw [q.radix4_eq x r s v vals _ ok] at hz
    rw [fourAt_eq hz,hw]
    exact Nat.mod_eq_of_lt small

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.RowSpec
