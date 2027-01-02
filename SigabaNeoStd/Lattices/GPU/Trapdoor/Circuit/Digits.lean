import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Digits

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Expansion
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Shape Scratch
variable {C : Context} {r : C.Input} {s : Shape}

def planeSum (f : ℕ → IntWire C) (n : ℕ) : IntWire C :=
  IntWire.sumRange (fun i ↦ (f i).scale (2^(24*i))) 0 n

theorem planeSum_eq (f : ℕ → IntWire C) (n : ℕ) (r : C.Input) :
    (planeSum f n).read r = ∑ i ∈ Finset.range n, (f i).read r * 2^(24*i) := by
  have h := IntWire.read_sumRange (fun i ↦ (f i).scale (2^(24*i))) r
    (fun j ↦ ∑ i ∈ Finset.range j, (f i).read r * 2^(24*i))
    (by intro j; rw [Finset.sum_range_succ,IntWire.read_scale,Int.natCast_pow,Int.cast_ofNat_Int]) 0 n
  simpa only [planeSum,Finset.range_zero,Finset.sum_empty,zero_add,Nat.zero_add] using h

def initial (s : Shape) (x : Ram C) (i : ℕ) :=
  (Totals.vector s x i).scale (2^(208-s.scale))

def updated (s : Shape) (x : Ram C) (i : ℕ) :=
  let f (j : ℕ) (z : Bool) := x.array 3 (Digits.Advance.fromRight s z) 4 (Digits.atIndex s i j)
  (planeSum (fun j ↦ recover (f j false) (f j true)) planes).div (2^s.gap)

def field (z : ℤ) (d : ℕ) := z / 2^(24*d) % 2^24

theorem initial_eq (x : Ram C) (i d : ℕ) (r : C.Input) :
    Planes.signedDigit d (field ((initial s x i).read r) d) =
      Digits.Init.value s (Sample.vectorData s (x.read r)) i d := by
  rw [field,initial,IntWire.read_scale,Int.natCast_pow,Int.cast_ofNat_Int,Totals.vector_eq,
    Digits.Init.value,Planes.window_eq _ _ _ (by decide)]

theorem updated_eq (x : Ram C) (i d : ℕ) (r : C.Input) :
    Planes.signedDigit d (field ((updated s x i).read r) d) =
      Digits.Advance.value s (Sample.recovery s (x.read r)) i d := by
  simp only [Digits.Advance.value,Planes.stored,Planes.word_eq,Planes.planeSum,field,
    updated,IntWire.read_div,Int.natCast_pow,Int.cast_ofNat_Int,planeSum_eq,
    recover_eq,Ram.read_array,Digits.Advance.term,Sample.recovery,planes]

/-- Split a shared accumulator into the eleven 24-bit windows. The carry
identity used by the scalar kernel holds even for malformed input words. -/
abbrev Fields (C : Context) := Word C (24*planes)

def unpack (x : IntWire C) : Fields C :=
  x.data.wire.share (.constant 0 0) fun a _ ↦
    let z : IntWire _ := ⟨ofWord a,x.bias⟩
    Word.collectBlocks (fun d ↦ ((z.div (2^(24*d))).unsigned 24).low 24) planes

def fields (x : ℤ) := Unsigned.pack planes fun d ↦ BitVec.ofNat 24 (field x d).toNat

theorem unpack_eq (x : IntWire C) (r : C.Input) :
    (unpack x).bits r = fields (x.read r) := by
  unfold unpack
  apply Word.share_eq
  intro D u a _ ha _
  have h : (IntWire.mk (ofWord a) x.bias).read u = x.read r := by
    rw [IntWire.read,read_ofWord,ha]; rfl
  apply collect_eq
  intro d _
  rw [bits_low,IntWire.read_unsigned,IntWire.read_div,h,Int.natCast_pow,Int.cast_ofNat_Int]
  rfl

/-- The last field is signed. Both public primes exceed 2^24, so one
conditional addition suffices to form its canonical residue. -/
def residue (q : NatWire C) (d : ℕ) (b : Bool) :=
  if d = 10 then mux (q.lt (lit (2^23))) q (q.add (lit (Plane.prime b-2^24))) else q

theorem residue_eq {z : Fields C} {x : ℤ} (hz : z.bits r = fields x)
    (d : ℕ) (hd : d < planes) (b : Bool) :
    (residue (ofWord (block 24 z d)) d b).read r =
      (Planes.signedDigit d (field x d) % (Plane.prime b : ℤ)).toNat := by
  have lo : 0 ≤ field x d := Int.emod_nonneg _ (by decide)
  have hi : field x d < 2^24 := Int.emod_lt_of_pos _ (by decide)
  have hp : 2^24 < Plane.prime b := by cases b <;> decide
  have hf : (ofWord (block 24 z d)).read r = (field x d).toNat :=
    Word.scalar (block_eq hz d hd) (by omega)
  by_cases h : d = 10 ∧ 2^23 ≤ field x d
  · have pos : 0 ≤ field x d - 2^24 + Plane.prime b := by omega
    have lt : field x d - 2^24 + Plane.prime b < Plane.prime b := by omega
    rw [Planes.signedDigit,ite_eq_left h,← Int.add_emod_right (field x d-2^24),
      Int.emod_eq_of_lt pos lt,residue,ite_eq_left h.1,read_mux,test_lt,hf,read_lit,
      ite_eq_right (by simp only [decide_eq_true_eq]; omega),read_add,hf,read_lit]
    omega
  · rw [Planes.signedDigit,ite_eq_right h,Int.emod_eq_of_lt lo (by omega),residue]
    split
    · rw [read_mux,test_lt,hf,read_lit,ite_eq_left (decide_eq_true (by omega))]
    · exact hf

def store (s : Shape) (z : Fields C) (i d : ℕ) (b : Bool) : Write C :=
  ⟨3,Plane.start s b+4*Digits.atIndex s i d,4,residue (ofWord (block 24 z d)) d b⟩

def edits (s : Shape) (z : Fields C) (i : ℕ) : ℕ → List (Write C)
  | 0 => []
  | d+1 => edits s z i d ++ [store s z i d false,store s z i d true]

theorem edits_eq {z : Fields C} {x : ℤ} {v : Digits.Values} {i : ℕ}
    (hz : z.bits r = fields x) (hv : ∀ d, Planes.signedDigit d (field x d) = v i d)
    (n : ℕ) (hn : n ≤ planes) : (edits s z i n).map (Write.edit r) = Digits.edits s v i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edits,Digits.edits,List.map_append,ih (by omega)]
    simp only [List.map_cons,List.map_nil,store,Write.edit,residue_eq hz n hn,hv,Digits.store]

def update (s : Shape) (u : Buffers) (v : Bank → Digits.Values)
    (f : {D : Context} → Ram D → ℕ → IntWire D)
    (hf : ∀ {D : Context} (x : Ram D) (i d : ℕ) (r : D.Input),
      Planes.signedDigit d (field ((f x i).read r) d) = v (x.read r) i d) :
    Kernel u (fun B ↦ u.save (Digits.updated s B.memory (v B))) where
  gates _ x := rows u x s.cells (fun i ↦ unpack (f (wires u x) i)) fun y z ↦
    Write.store u y s.cells (fun j ↦ edits s (z j) j planes)
  correct _ x r := by
    apply rows_eq _ _ _ _ (fun a ↦ view u a =
      u.save (Digits.updated s (view u (x.bits r)).memory (v (view u (x.bits r)))))
    intro D d y z hy hz
    rw [Write.store_eq hy]
    apply save_eq
    apply Write.scatter_eq (by rw [hy,observe_memory])
    intro i hi
    have e := hz i hi
    rw [unpack_eq] at e
    apply edits_eq e _ planes le_rfl
    intro j
    rw [hf,read_wires]

def initDigits (s : Shape) (u : Buffers) : Kernel u (Sample.initDigits s u) :=
  update s u (fun B ↦ Digits.Init.value s (Sample.vectorData s B)) (initial s) initial_eq

def advance (s : Shape) (u : Buffers) : Kernel u (Sample.advance s u) :=
  update s u (fun B ↦ Digits.Advance.value s (Sample.recovery s B)) (updated s) updated_eq

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Expansion
