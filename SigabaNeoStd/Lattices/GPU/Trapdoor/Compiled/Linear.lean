import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.GPU.PTX.Block.Integer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Limits

/-! The three-dimensional CUDA grid and the exact PTX arithmetic for a
linear allocation. The bound is on the length in words, not on the degree. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Linear

open PtxSym.Block PtxSym.Block.Scalar.IntOp Lachesis Lachesis.Front Launch

abbrev dims (n : ℕ) := linearGrid n 256
abbrev Threads (n : ℕ) := Fin (Lachesis.PTX.vol (dims n)) × Fin 256

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {n : ℕ}

def index (t : Threads n) := t.1.val*256+t.2.val

def atWidth (d : ℕ × ℕ × ℕ) (c t width : ℕ) :=
  let p := pos d c
  let r := (wide d.2.1 p.2.2 + extend p.2.1)%2^64
  let b := ((r*extend d.1)%2^64+extend p.1)%2^64
  ((b*extend width)%2^64+extend (t%width))%2^64

abbrev offset (d : ℕ × ℕ × ℕ) (c t : ℕ) := atWidth d c t 256

theorem unique (t u : Threads n) (h : index t = index u) : t = u := by
  have := t.2.isLt
  have := u.2.isLt
  unfold index at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cover (h : 0 < n ∧ n < 2^61) {i : ℕ} (hi : i < n) :
    ∃ t : Threads n, index t = i := by
  have hc : n ≤ Lachesis.PTX.vol (dims n)*256 := (linearGrid_covers h).1
  exact ⟨(⟨i/256,by omega⟩,⟨i%256,Nat.mod_lt _ (by decide)⟩),
    by change i/256*256+i%256 = i; omega⟩

theorem bounded (h : 0 < n ∧ n < 2^61) (t : Threads n) : index t < 2^64 := by
  have hc : Lachesis.PTX.vol (dims n)*256 < 2^64 := (linearGrid_covers h).2
  apply lt_trans _ hc
  rw [Nat.mul_comm _ 256]
  unfold index
  rw [Nat.mul_comm _ 256]
  exact Coordinates.bound t.2.isLt t.1.isLt

theorem arithmetic {d : ℕ × ℕ × ℕ} {c t w : ℕ} (hg : Grid d)
    (hc : c < Lachesis.PTX.vol d) (raw : t < w) (hw : w < 2^32) (hc' : c*w+t < 2^64) :
    atWidth d c t w = c*w+t := by
  let p := pos d c
  obtain ⟨⟨gx,gx'⟩,⟨gy,gy'⟩,gz,gz'⟩ := hg
  have px : p.1 < d.1 := Nat.mod_lt _ gx
  have py : p.2.1 < d.2.1 := Nat.mod_lt _ gy
  have pz : p.2.2 < d.2.2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos gx gy)).2
    rw [Nat.mul_comm]
    exact hc
  have row := Coordinates.bound py pz
  have rows := Nat.mul_le_mul gy' gz'
  have back : (d.2.1*p.2.2+p.2.1)*d.1 + p.1 = c := by
    have eq : linearIndex d p = c := Coordinates.from_pos _ _
    rw [← eq]
    unfold linearIndex
    ring
  have bound : c ≤ c*w := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt raw)
  unfold atWidth
  change (((((wide d.2.1 p.2.2 + extend p.2.1)%2^64*extend d.1)%2^64+
    extend p.1)%2^64*extend w)%2^64+extend (t%w))%2^64 = c*w+t
  simp (disch:=omega) only [wide_eq,extend_eq,Nat.mod_eq_of_lt,back]

theorem offset_eq (h : 0 < n ∧ n < 2^61) (t : Threads n) :
    offset (dims n) t.1 t.2 = index t :=
  arithmetic (linearGrid_ok h) t.1.isLt t.2.isLt (by decide) (bounded h t)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Linear
