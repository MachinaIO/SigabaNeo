import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Modular

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.RawDot
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform SigabaNeo.Lattices.GPU.Runtime Modular
variable {C : Context} {m : ℕ}

local notation "B" => (2^64 : ℕ)

/-- The high half of the reciprocal product suffices even for a noncanonical
key. The accumulator is reduced at the schedule's public batch boundaries. -/
def reduce (x : NatWire C) (p : ℕ) :=
  x.share (lit (Barrett.reciprocal p)) fun a mu ↦
    correct p (a.sub (((a.mul mu).shr 128).mul (lit p)))

@[simp] theorem reduce_eq (x : NatWire C) (p : ℕ) (r : C.Input) :
    (reduce x p).read r = Barrett.reduce (x.read r) p := by
  apply read_share
  intro D s a mu ha hm
  simp only [correct_eq,read_sub,read_mul,read_shr,read_lit,ha,hm,
    Barrett.reduce,Barrett.difference,Barrett.estimate_eq]
  rfl

def wide (x : NatWire C) (p : ℕ) :=
  x.share (lit p) fun a q ↦
    let v := a.clip 64
    mux (((a.shr 64).clip 64).eq (lit 0)) (mux (v.lt q) v (v.rem p)) (reduce a p)

@[simp] theorem wide_eq (x : NatWire C) (p : ℕ) (r : C.Input) :
    (wide x p).read r = Dot.wideMod (x.read r) p := by
  apply read_share
  intro D s a q ha hq
  simp only [read_mux,NatWire.test_eq,test_lt,read_clip,read_shr,read_lit,read_rem,ha,hq,
    reduce_eq,decide_eq_true_eq,Dot.wideMod]

def gather (x : Fin m → NatWire C) (i : ℕ) :=
  if h : i < m then x ⟨i,h⟩ else lit 0

def loop (p b : ℕ) (x y : Bus C) (m : ℕ) :
    ℕ → ℕ → NatWire C → NatWire C → ℕ → NatWire C × NatWire C
  | 0, _, a, w, _ => (a,w)
  | f+1, i, a, w, pd =>
    if i < m then
      let v := (x i).mul (y i)
      if b = 0 then loop p b x y m f (i+4) (add64 a (reduce v p) p) w pd
      else
        let z := (w.add v).clip 128
        if pd+1 = b then loop p b x y m f (i+4) a (wide z p) 0
        else loop p b x y m f (i+4) a z (pd+1)
    else (a,w)

def pairRead (r : C.Input) (v : NatWire C × NatWire C) := (v.1.read r,v.2.read r)

theorem loop_eq (p b : ℕ) (x y : Bus C) (m f i : ℕ) (a w : NatWire C) (pd : ℕ)
    (r : C.Input) :
    pairRead r (loop p b x y m f i a w pd) =
      Dot.loop p b (Network.values x r) (Network.values y r) m f i (a.read r) (w.read r) pd := by
  induction f generalizing i a w pd with
  | zero => rfl
  | succ f ih =>
    rw [loop,Dot.loop]
    split_ifs <;> first | rfl | (simp only [ih,add64_eq,reduce_eq,wide_eq,read_clip,read_add,read_mul,Dot.mulMod64]; rfl)

def partialWord (p : ℕ) (x y : Fin m → NatWire C) (i : ℕ) :=
  let b := Dot.batch p
  let v := loop p b (gather x) (gather y) m m i (lit 0) (lit 0) 0
  if b ≠ 0 then (wide v.2 p).clip 64 else v.1

def value (x : Fin m → NatWire C) (r : C.Input) := fun i ↦ (x i).read r

theorem partial_eq (p : ℕ) (x y : Fin m → NatWire C) (i : ℕ) (r : C.Input) :
    (partialWord p x y i).read r = Dot.slice p (value x r) (value y r) i := by
  have g (z : Fin m → NatWire C) :
      Network.values (gather z) r = Dot.gather (value z r) := by
    funext j
    unfold Network.values gather Dot.gather
    split <;> simp only [read_lit,value]
  have e := loop_eq p (Dot.batch p) (gather x) (gather y) m m i (lit 0) (lit 0) 0 r
  rw [g,g,read_lit] at e
  unfold partialWord Dot.slice
  rw [← e]
  simp only [Dot.flush,pairRead,apply_ite (fun z : NatWire C ↦ z.read r),read_clip,wide_eq]

def dot (p : ℕ) (x y : Fin m → NatWire C) :=
  let d := partialWord p x y
  add64 (add64 (add64 (d 0) (d 1) p) (d 2) p) (d 3) p

theorem dot_eq (p : ℕ) (x y : Fin m → NatWire C) (r : C.Input) :
    (dot p x y).read r = Dot.product p (value x r) (value y r) := by
  simp only [dot,add64_eq,partial_eq,Dot.product]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.RawDot
