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
  Modular.shoup L L (q.p%L) a ((q.root x i).clip 32) ((q.root x (q.n+i)).shr 32)

def scale32 (x : Ram C) (a : NatWire C) :=
  Modular.shoup L L (q.p%L) a ((q.root x (2*q.n)).clip 32)
    ((q.root x (2*q.n+1)).shr 32)

@[simp] theorem mul32_eq (x : Ram C) (a : NatWire C) (i : ℕ) (r : C.Input) :
    (q.mul32 x a i).read r = times32 (q.data (x.read r)) q.n (a.read r) i := by
  simp only [mul32,Modular.shoup_eq,read_clip,read_shr,root_eq]
  rfl

@[simp] theorem scale32_eq (x : Ram C) (a : NatWire C) (r : C.Input) :
    (q.scale32 x a).read r = scaled (q.data (x.read r)) q.n (a.read r) := by
  simp only [scale32,Modular.shoup_eq,read_clip,read_shr,root_eq]
  rfl

def butterfly32 (x : Ram C) (j : ℕ) (a b : NatWire C) :=
  let p := q.p%L
  let z := if q.inv then q.mul32 x b (2*j) else b
  let sum := (Modular.correct p ((z.add a).clip 32)).clip 32
  let sub := Modular.subWord L p a z
  (sum, if q.inv then sub else q.mul32 x sub (2*j))

theorem butterfly32_eq (x : Ram C) (j : ℕ) (a b : NatWire C) (r : C.Input) :
    ((q.butterfly32 x j a b).1.read r,(q.butterfly32 x j a b).2.read r) =
      Tile.combine (q.data (x.read r)) q.n q.inv j (a.read r) (b.read r) := by
  cases e : q.inv <;>
    simp only [butterfly32,e,Bool.false_eq_true,ite_false,ite_true,read_clip,
      Modular.correct_eq,read_add,mul32_eq,Modular.subWord_eq] <;> rfl

@[simp] theorem low32_eq (x : Ram C) (j : ℕ) (a b : NatWire C) (r : C.Input) :
    (q.butterfly32 x j a b).1.read r =
      (Tile.combine (q.data (x.read r)) q.n q.inv j (a.read r) (b.read r)).1 :=
  congrArg Prod.fst (q.butterfly32_eq x j a b r)

@[simp] theorem high32_eq (x : Ram C) (j : ℕ) (a b : NatWire C) (r : C.Input) :
    (q.butterfly32 x j a b).2.read r =
      (Tile.combine (q.data (x.read r)) q.n q.inv j (a.read r) (b.read r)).2 :=
  congrArg Prod.snd (q.butterfly32_eq x j a b r)

def radix2 (x : Ram C) (s : ℕ) (v : Runtime.Bus C) (g k : ℕ) :=
  let i := slot s 2 g
  let z := q.butterfly32 x (twiddle q.n.log2 (s+1) (i 0)) (v (i 0)) (v (i 1))
  if k = 0 then z.1 else z.2

def radix4 (x : Ram C) (s : ℕ) (v : Runtime.Bus C) (g k : ℕ) :=
  let i := slot s 4 g
  let f := fun j a ↦ q.butterfly32 x (twiddle q.n.log2 (s+j) (i a))
  if q.inv then
    let u := f 1 0 (v (i 0)) (v (i 1))
    let w := f 1 2 (v (i 2)) (v (i 3))
    let a := f 2 0 u.1 w.1
    let b := f 2 1 u.2 w.2
    if k = 0 then a.1 else if k = 1 then b.1 else if k = 2 then a.2 else b.2
  else
    let u := f 2 0 (v (i 0)) (v (i 2))
    let w := f 2 1 (v (i 1)) (v (i 3))
    let a := f 1 0 u.1 w.1
    let b := f 1 2 u.2 w.2
    if k = 0 then a.1 else if k = 1 then a.2 else if k = 2 then b.1 else b.2

def tilePass (x : Ram C) (s j : ℕ) (v : Runtime.Bus C) (i : ℕ) :=
  if j = 1 then q.radix2 x s v (owner s 2 i) (rankIn s 2 i)
  else q.radix4 x s v (owner s 4 i) (rankIn s 4 i)

theorem tilePass_eq (pow : q.n = 2^q.n.log2) (x : Ram C) (r : C.Input)
    (s j : ℕ) (width : j = 1 ∨ j = 2) (room : s+j ≤ q.n.log2)
    (v : Runtime.Bus C) (vals : ℕ → ℕ) (prev : ∀ k < q.n, (v k).read r = vals k)
    (i : ℕ) (hi : i < q.n) :
    (q.tilePass x s j v i).read r = Tile.pass (q.data (x.read r)) q.n q.inv s j vals i := by
  have slots := groups pow room
  have ok (k : ℕ) (hk : k < 2^j) := prev _ (slots.inside (slots.owner_lt hi) hk)
  rcases width with rfl | rfl
  · change ∀ k < 2, (v (slot s 2 (owner s 2 i) k)).read r = _ at ok
    simp only [tilePass,ite_true,radix2,apply_ite (fun a : NatWire C ↦ a.read r),
      low32_eq,high32_eq,ok 0 (by decide),ok 1 (by decide),Tile.pass,Tile.two]
    rfl
  · change ∀ k < 4, (v (slot s 4 (owner s 4 i) k)).read r = _ at ok
    simp only [tilePass,ite_eq_right (show 2 ≠ 1 by decide),radix4,
      apply_ite (fun a : NatWire C ↦ a.read r),low32_eq,high32_eq,ok 0 (by decide),
      ok 1 (by decide),ok 2 (by decide),ok 3 (by decide),Tile.pass,Tile.four]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.RowSpec
