import SigabaNeoStd.Lattices.GPU.Run.Project.Reduction

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

/-! A single contiguous matrix window and the ordered subset of limbs
selected by the mxx coefficient-domain projection. The last partial CTA
still runs all 128 lanes. -/

structure Param where
  matrix : Dim
  degree : ℕ
  source : ℕ
  target : ℕ
  q : ℕ → UInt64
  keep : ℕ → ℕ
  rows : 0 < matrix.rows
  cols : 0 < matrix.cols
  hd : 0 < degree
  window : matrix.polys * degree ≤ 65535*128
  src : 0 < source ∧ source ≤ 64
  dst : 0 < target ∧ target ≤ source
  retained : ∀ j < target, keep j < source
  pos : ∀ j < source, 0 < (q j).toNat

abbrev Data := ℕ → UInt64
abbrev Layout := Native.Layout

namespace Param
variable (p : Param)

def Fits (w : ℕ) := ∀ j < p.source, (p.q j).toNat < 2^(8*w)
def count := p.matrix.polys*p.degree
def inputsN := p.source*p.count
def outputsN := p.target*p.count
def num (b : Bool) := if b then p.target else p.source
def modulus (b : Bool) (j : ℕ) := p.q (if b then p.keep j else j)
def value (w : ℕ) (f : Data) (i j : ℕ) := truncate w (f (j*p.count+i)) % p.q j
def project (w : ℕ) (f : Data) (i : ℕ) :=
  p.value w f (i%p.count) (p.keep (i/p.count))

theorem get (w : ℕ) (f : Data) {i : ℕ} (h : i < p.count) (j : ℕ) :
    p.project w f (j*p.count+i) = p.value w f i (p.keep j) := by
  rw [project,div_pair _ h,mod_pair _ h]

theorem bound (w : ℕ) (f : Data) (i j : ℕ) (hw : w = 4 ∨ w = 8) :
    (p.value w f i j).toNat < 2^(8*w) := by
  rw [value,UInt64.toNat_mod,truncate_val hw]
  exact (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (by positivity))

theorem count_pos : 0 < p.count := Nat.mul_pos (Nat.mul_pos p.rows p.cols) p.hd
theorem in_pos : 0 < p.inputsN := Nat.mul_pos p.src.1 p.count_pos
theorem out_pos : 0 < p.outputsN := Nat.mul_pos p.dst.1 p.count_pos
theorem nlt : p.count < 2^32 := p.window.trans_lt (by decide)
theorem dlt : p.degree < 2^32 :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.rows p.cols)).trans_lt p.nlt
theorem clt : p.matrix.cols < 2^32 :=
  ((Nat.le_mul_of_pos_left _ p.rows).trans (Nat.le_mul_of_pos_right _ p.hd)).trans_lt p.nlt
theorem in_size : p.inputsN ≤ 64*(65535*128) := Nat.mul_le_mul p.src.2 p.window
theorem out_size : p.outputsN ≤ 64*(65535*128) :=
  Nat.mul_le_mul (p.dst.2.trans p.src.2) p.window
theorem few (b : Bool) : p.num b ≤ 64 := by
  cases b
  · exact p.src.2
  · exact p.dst.2.trans p.src.2

def gx := UInt32.ofNat ((p.count+127)/128)

theorem xeq : p.gx.toNat = (p.count+127)/128 := by
  rw [gx,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
  have := p.nlt
  omega

theorem dim : Native.Shape p.gx 1 1 128 := by
  have := p.nlt
  have := p.count_pos
  constructor <;> first | decide | (rw [xeq];omega)

def metadata (w : ℕ) (i : ℕ) : UInt64 :=
  if i = 0 then u p.source else if i = 1 then u p.target
  else if i = 2 then u (p.source-p.target) else if i = 4 then (if w = 4 then 1 else 0)
  else if 5 ≤ i ∧ i < 5+p.target then u (p.keep (i-5))
  else if 133 ≤ i ∧ i < 133+p.source then p.q (i-133)
  else if 197 ≤ i ∧ i < 197+p.target then p.modulus true (i-197)
  else if 16837 ≤ i ∧ i < 16837+p.source then u (reciprocal (8*w) (p.q (i-16837)).toNat)
  else if 16901 ≤ i ∧ i < 16901+p.target then
    u (reciprocal (8*w) (p.modulus true (i-16901)).toNat)
  else 0

theorem meta_keep (w : ℕ) {j : ℕ} (h : j < p.target) :
    p.metadata w (5+j) = u (p.keep j) := by
  simp [metadata,h]
  split_ifs <;> first | rfl | omega

theorem meta_q (w : ℕ) {j : ℕ} (h : j < p.source) :
    p.metadata w (133+j) = p.q j := by
  have := p.dst.2.trans p.src.2
  simp [metadata,h,show ¬133+j < 5+p.target by omega]
  split_ifs <;> first | rfl | omega

theorem meta_r (w : ℕ) {j : ℕ} (h : j < p.source) :
    p.metadata w (16837+j) = u (reciprocal (8*w) (p.q j).toNat) := by
  have := p.dst.2.trans p.src.2
  have := p.src.2
  simp [metadata,h,show ¬16837+j < 5+p.target by omega,
    show ¬16837+j < 133+p.source by omega,show ¬16837+j < 197+p.target by omega]
  split_ifs <;> first | rfl | omega

def inputs (w : ℕ) (f : Data) : Native.Inputs :=
  ![array w p.inputsN f,ofWords 16965 (p.metadata w)]
def sizes (w : ℕ) : Native.Sizes := fun _ => w*p.outputsN
def output (w : ℕ) (f : Data) := array w p.outputsN (p.project w f)
def call (w : ℕ) (f : Data) := Native.call p.gx 1 1 128 (p.inputs w f) (p.sizes w)

def base (w : ℕ) (L : Layout) (dest : Bool) (j : ℕ) :=
  (if dest then L.outAddrs 0 else L.inAddrs 0) + w*(j*p.matrix.polys*p.degree)
def descriptor (w : ℕ) (L : Layout) (dest : Bool) (j : ℕ) :=
  field w (p.base w L dest j) p.matrix.cols p.degree j (p.modulus dest j)
def batch (w : ℕ) (L : Layout) (dest : Bool) (i : ℕ) :=
  if i/6 < p.num dest then p.descriptor w L dest (i/6) (i%6) else 0

theorem desc (w : ℕ) (L : Layout) (b : Bool) {j a : ℕ} (hj : j < p.num b) (ha : a < 6) :
    p.batch w L b (6*j+a) = p.descriptor w L b j a := by
  simp [batch,show (6*j+a)/6 = j by omega,show (6*j+a)%6 = a by omega,hj]

def bind (w : ℕ) : Binding 2 1 :=
  ⟨fun L => [Native.words 384 (p.batch w L false), Native.words 384 (p.batch w L true),
    L.inAddrs 1,p.matrix.cols,p.degree,p.count,0,0],false⟩

end Param

abbrev Id (p : Param) := Fin (p.gx.toNat*1*1) × Fin 128
variable {p : Param}

def idx (t : Id p) := t.1.val*128+t.2.val
def row (t : Id p) := idx t/p.degree/p.matrix.cols
def col (t : Id p) := idx t/p.degree%p.matrix.cols
def coeff (t : Id p) := idx t%p.degree
def Active (t : Id p) := idx t < p.count

theorem inj : Function.Injective (@idx p) := by
  intro t v h
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cover {i : ℕ} (hi : i < p.count) : ∃ t : Id p, idx t = i := by
  exact ⟨(⟨i/128,by simp [p.xeq];omega⟩,⟨i%128,by omega⟩),pair_eq i 128⟩

theorem ilt (t : Id p) : idx t < 2^64 := by
  have ht : t.1.val < p.gx.toNat := by simpa using t.1.isLt
  have := ht.trans p.gx.toNat_lt
  unfold idx
  omega

end SigabaNeo.Lattices.GPU.Project
