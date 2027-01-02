import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Modular
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Canonical

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.RawDot
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform SigabaNeo.Lattices.GPU.Runtime Modular
variable {C : Context} {m : ℕ}

/-- The ordinary product path uses two words at most. Keep the raw
Barrett calculation only for the total model on wider inputs. -/
def reduce (x : NatWire C) (p : ℕ) :=
  if x.width ≤ 128 then x.rem p
  else x.share (lit (Barrett.reciprocal p)) fun a mu ↦
    correct p (a.sub (((a.mul mu).shr 128).mul (lit p)))

@[simp] theorem reduce_eq (x : NatWire C) (p : ℕ) (r : C.Input) :
    (reduce x p).read r = Barrett.reduce (x.read r) p := by
  rw [reduce]
  split
  · rename_i h
    rw [read_rem]
    by_cases hp : p = 0
    · simp [hp,Barrett.reduce,Barrett.difference]
    have fit := (x.bound r).trans_le (Nat.pow_le_pow_right (by decide) h)
    exact (Barrett.reduce_eq (by omega) fit).symm
  · apply read_share
    intro D s a mu ha hm
    simp only [correct_eq,read_sub,read_mul,read_shr,read_lit,ha,hm,
      Barrett.reduce,Barrett.difference,Barrett.estimate_eq]
    rfl

private theorem wide_eq {v : ℕ} (p : ℕ) (hv : v < 2^128) :
    Dot.wideMod v p = v % p := by
  by_cases h : p = 0
  · simp only [h,Dot.wideMod,Barrett.reduce,Barrett.difference,Nat.mul_zero,Nat.sub_zero,
      Nat.mod_zero,ite_self]
    split_ifs <;> omega
  exact Dot.wideMod_eq (by omega) hv

/-- Wrap as in the kernel without padding a short partial sum to 128 bits. -/
def wrap (x : NatWire C) := if x.width ≤ 128 then x else x.clip 128

theorem wrap_eq (x : NatWire C) (r : C.Input) :
    (wrap x).read r = x.read r % 2^128 := by
  unfold wrap
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt ((x.bound r).trans_le (Nat.pow_le_pow_right (by decide) h))).symm
  · exact read_clip ..

def gather (x : Fin m → NatWire C) (i : ℕ) :=
  if h : i < m then x ⟨i,h⟩ else lit 0

/-- The pending count is public. An empty slice or a complete batch
already holds its residue, so the final store needs only its low wires. -/
def flush (p b pd : ℕ) (a w : NatWire C) :=
  if b = 0 then a else (if pd = 0 then w else w.rem p).clip 64

theorem flush_zero_work (p b : ℕ) (a w : NatWire C) :
    (flush p b 0 a w).wire.net.schedule.count =
      if b = 0 then a.wire.net.schedule.count else w.wire.net.schedule.count := by
  unfold flush
  by_cases h : b = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_left rfl]
    exact Word.slice_work ..

def loop (p b : ℕ) (x y : Bus C) (m : ℕ) :
    ℕ → ℕ → NatWire C → NatWire C → ℕ → NatWire C
  | 0, _, a, w, pd => flush p b pd a w
  | f+1, i, a, w, pd =>
    if i < m then
      let v := (x i).mul (y i)
      if b = 0 then loop p b x y m f (i+4) (add64 a (reduce v p) p) w pd
      else
        let z := wrap (w.add v)
        if pd+1 = b then loop p b x y m f (i+4) a (z.rem p) 0
        else loop p b x y m f (i+4) a z (pd+1)
    else flush p b pd a w

theorem loop_eq (p b : ℕ) (x y : Bus C) (m f i : ℕ) (a w : NatWire C) (pd : ℕ)
    (r : C.Input) (hw : w.read r < 2^128) (empty : pd = 0 → w.read r % p = w.read r) :
    (loop p b x y m f i a w pd).read r =
      Dot.flush p b (Dot.loop p b (Network.values x r) (Network.values y r)
        m f i (a.read r) (w.read r) pd) := by
  have done (a w : NatWire C) (pd : ℕ) (hw : w.read r < 2^128)
      (empty : pd = 0 → w.read r % p = w.read r) :
      (flush p b pd a w).read r = Dot.flush p b (a.read r,w.read r) := by
    rw [flush,Dot.flush]
    by_cases h : b = 0
    · simp [h]
    rw [ite_eq_right h,ite_eq_left h,wide_eq p hw,read_clip]
    split
    · rename_i h0; rw [empty h0]
    · rw [read_rem]
  induction f generalizing i a w pd with
  | zero =>
    rw [loop,Dot.loop]
    exact done a w pd hw empty
  | succ f ih =>
    rw [loop,Dot.loop]
    by_cases hi : i < m
    · simp only [hi,ite_true]
      by_cases hb : b = 0
      · rw [ite_eq_left hb,ite_eq_left hb,ih _ _ _ _ hw empty,add64_eq,reduce_eq,read_mul]
        rfl
      let z := wrap (w.add ((x i).mul (y i)))
      have he : z.read r = (w.read r + (x i).read r * (y i).read r) % 2^128 := by
        rw [wrap_eq,read_add,read_mul]
      have hz : z.read r < 2^128 := he.trans_lt (Nat.mod_lt _ (by decide))
      rw [ite_eq_right hb,ite_eq_right hb]
      by_cases hp : pd+1 = b
      · have fin : (z.rem p).read r < 2^128 := by
          rw [read_rem]; exact (Nat.mod_le _ _).trans_lt hz
        rw [ite_eq_left hp,ite_eq_left hp,ih _ _ _ _ fin (by simp),read_rem,← wide_eq p hz,he]
        rfl
      · rw [ite_eq_right hp,ite_eq_right hp,ih _ _ _ _ hz (by simp),he]
        rfl
    · rw [ite_eq_right hi,ite_eq_right hi]
      exact done a w pd hw empty

def partialWord (p : ℕ) (x y : Fin m → NatWire C) (i : ℕ) :=
  loop p (Dot.batch p) (gather x) (gather y) m m i (lit 0) (lit 0) 0

def value (x : Fin m → NatWire C) (r : C.Input) := fun i ↦ (x i).read r

theorem partial_eq (p : ℕ) (x y : Fin m → NatWire C) (i : ℕ) (r : C.Input) :
    (partialWord p x y i).read r = Dot.slice p (value x r) (value y r) i := by
  have g (z : Fin m → NatWire C) :
      Network.values (gather z) r = Dot.gather (value z r) := by
    funext j
    unfold Network.values gather Dot.gather
    split <;> simp only [read_lit,value]
  have e := loop_eq p (Dot.batch p) (gather x) (gather y) m m i (lit 0) (lit 0) 0 r
    (by rw [read_lit]; decide) (by simp)
  rw [g,g,read_lit] at e
  exact e

/-- For short inner dimensions, omit the empty rows from the final
sum whenever the surviving terms are known to be canonical. The test
only inspects public word widths and at most three pairs of operands. -/
def dot (p : ℕ) (x y : Fin m → NatWire C) :=
  let d := partialWord p x y
  let two := add64 (d 0) (d 1) p
  let three := add64 two (d 2) p
  if m < 4 ∧ 0 < p ∧ p < 2^64 ∧ ∀ i, (x i).width ≤ 64 ∧ (y i).width ≤ 64 then
    if m ≤ 1 then d 0 else if m ≤ 2 then two else three
  else add64 three (d 3) p

private theorem empty (p : ℕ) (x y : Fin m → ℕ) (i : ℕ) (le : m ≤ i) :
    Dot.slice p x y i = 0 := by
  have stop (f : ℕ) :
      Dot.loop p (Dot.batch p) (Dot.gather x) (Dot.gather y) m f i 0 0 0 = (0,0) := by
    cases f <;> simp [Dot.loop,not_lt.mpr le]
  rw [Dot.slice,stop,Dot.flush]
  simp [wide_eq p (by decide : 0 < 2^128)]

theorem dot_eq (p : ℕ) (x y : Fin m → NatWire C) (r : C.Input) :
    (dot p x y).read r = Dot.product p (value x r) (value y r) := by
  simp only [dot,apply_ite (fun z : NatWire C ↦ z.read r),add64_eq,partial_eq,Dot.product]
  split
  · rename_i ok
    obtain ⟨hm,hp,hb,hw⟩ := ok
    let d := Dot.slice p (value x r) (value y r)
    have hl (i : ℕ) : d i < p := ProductBound.slice_lt hp hb
      (fun j ↦ ((x j).bound r).trans_le (Nat.pow_le_pow_right (by decide) (hw j).1))
      (fun j ↦ ((y j).bound r).trans_le (Nat.pow_le_pow_right (by decide) (hw j).2)) i
    have skip (i : ℕ) (le : m ≤ i) {a : ℕ} (ha : a < p) : Dot.addMod64 a (d i) p = a := by
      rw [Dot.addMod64_eq hb.le ha (hl i),show d i = 0 from empty _ _ _ _ le,Nat.add_zero,
        Nat.mod_eq_of_lt ha]
    have h := ProductBound.add hp hb (hl 0) (hl 1)
    rw [skip 3 (by omega) (ProductBound.add hp hb h (hl 2))]
    split
    · rw [skip 2 (by omega) h,skip 1 (by omega) (hl 0)]
    · split
      · rw [skip 2 (by omega) h]
      · rfl
  · rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.RawDot
