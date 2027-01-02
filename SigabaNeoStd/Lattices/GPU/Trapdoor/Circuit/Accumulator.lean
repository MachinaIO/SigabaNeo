import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Reduction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Statistics

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Totals
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled PtxSym Scratch
variable {C : Context} {r : C.Input} {n : ℕ}

def pair (y : Ram C) (b : ℕ) : IntWire C :=
  (IntWire.lift (y.word 3 b 8)).add
    ((IntWire.signed 64 (y.word 3 (b+8) 8)).scale (2^64))

@[simp] theorem pair_eq (y : Ram C) (b : ℕ) (r : C.Input) :
    (pair y b).read r = Sample.pair (y.read r) b := by
  rw [pair,IntWire.read_add,IntWire.read_lift,IntWire.read_scale,signed_eq,
    Ram.read_word,Ram.read_word,Int.natCast_pow,Int.cast_ofNat_Int,mul_comm,Sample.pair]

def vector (s : Shape) (y : Ram C) (i : ℕ) := pair y (s.v+16*i)

@[simp] theorem vector_eq (s : Shape) (y : Ram C) (i : ℕ) (r : C.Input) :
    (vector s y i).read r = Sample.vectorData s (y.read r) i := pair_eq ..

/-- Bind the signed result once, then wire its two 64-bit limbs. -/
def split (x : IntWire C) : Word C (64+64) :=
  x.data.wire.share (.constant 0 0) fun y _ ↦
    let z : IntWire _ := ⟨ofWord y,x.bias⟩
    ((Reduce.hi z).low 64).cat ((Reduce.lo z).low 64)

def halves (a : ℤ) := BitVec.ofNat 64 (Sum.hi a) ++ BitVec.ofNat 64 (Sum.lo a)

theorem split_eq (x : IntWire C) (r : C.Input) : (split x).bits r = halves (x.read r) := by
  unfold split
  apply Word.share_eq
  intro D s y _ hy _
  have eq : (IntWire.mk (ofWord y) x.bias).read s = x.read r := by
    rw [IntWire.read,read_ofWord,hy]; rfl
  rw [Word.bits_cat,bits_low,bits_low,Reduce.hi_eq,Reduce.lo_eq,eq]
  rfl

def low (v : Word C (64+64)) := ofWord (Word.lower 64 64 v)
def high (v : Word C (64+64)) := ofWord (Word.upper 64 64 v)

theorem halves_eq {v : Word C (64+64)} {a : ℤ} (hv : v.bits r = halves a) :
    (low v).read r = Sum.lo a ∧ (high v).read r = Sum.hi a := by
  obtain ⟨h,l⟩ := Word.split_bits (m:=64) (n:=64) hv
  exact ⟨Word.scalar l (Sum.lo_lt _),Word.scalar h (Sum.hi_lt _)⟩

def limb (z : ℕ → Word C (64+64)) (j : ℕ) :=
  if j%2 = 0 then low (z (j/2)) else high (z (j/2))

theorem write_eq {x : Ram C} {M : Mem} (hx : x.read r = observe M)
    (b : ℕ) {z : ℕ → Word C (64+64)} {v : ℕ → ℤ}
    (hz : ∀ i < n, (z i).bits r = halves (v i)) :
    (x.paint 3 b 8 (fun j ↦ decide (j < 2*n)) (limb z)).read r =
      observe (Sum.writeArray M 3 b n v) := by
  rw [Ram.paint_eq hx]
  funext k j
  simp only [observe,Sum.writeArray,Block.Word.paint,decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨l,t⟩ := halves_eq (hz ((j-b)/8/2) (by omega))
    unfold limb Sum.limb
    split <;> first | rw [l] | rw [t]
  · rfl

variable (s : Shape)

def dotLane (x : Ram C) (c k : ℕ) :=
  let i := Sum.Dot.cell s c k
  if i < s.cells then
    let j := Digits.atIndex s i (Sum.Dot.layer s c)
    (vector s x i).mul (centered (x.array 3 s.drawBytes 4 j))
  else IntWire.const 0

def dotTile (x : Ram C) (c : ℕ) := split (Reduce.sum (dotLane s x c))

theorem dotTile_eq (x : Ram C) (c : ℕ) (r : C.Input) :
    (dotTile s x c).bits r = halves (Reduction.block
      (Sum.Dot.term s (Sample.vectorData s (x.read r)) ((x.read r).array 3 s.drawBytes 4) c)) := by
  rw [dotTile,split_eq,Reduce.sum_eq]
  apply congrArg (fun y ↦ halves (Reduction.block y))
  funext k
  simp only [Reduce.reads,dotLane,Sum.Dot.term]
  split <;> simp only [IntWire.read_mul,IntWire.read_const,vector_eq,centered_eq,Ram.read_array]

def storeTile (z : Word C (64+64)) (j : ℕ) : List (Write C) :=
  [⟨3,Sum.location s j,8,low z⟩,⟨3,Sum.location s j+8,8,high z⟩]

def dot (u : Buffers) : Kernel u (Sample.dot s u) where
  gates _ x := rows u x (Sum.Dot.count s) (dotTile s (wires u x)) fun y z ↦
    freeze u (Write.scatter y (Sum.Dot.count s) fun j ↦ storeTile s (z j) j)
  correct _ x r := by
    apply rows_eq _ _ _ _ (fun v ↦ view u v = Sample.dot s u (view u (x.bits r)))
    intro D d y z hy hz
    apply save_eq
    apply Write.scatter_eq (by rw [hy,observe_memory])
    intro j hj
    have e := hz j hj
    rw [dotTile_eq,read_wires] at e
    obtain ⟨l,t⟩ := halves_eq e
    simp only [storeTile,List.map_cons,List.map_nil,Write.edit,l,t,Sum.partials,Sum.halves]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Totals
