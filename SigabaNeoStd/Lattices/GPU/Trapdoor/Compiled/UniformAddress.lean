import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformLayout

/-! # Byte offsets formed by the key sampler

All operations here include the register truncation in the decoded code.
Bounds on the final byte address suffice even when an intermediate product
is used only modulo the address width. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

variable {q : Args} {s : Shape} {i key : ℕ}

def twice (x : ℕ) := (x <<< 1)%2^32
def tables (s : Shape) := extend ((twice s.count+4)%2^32)
def codeWidth (s : Shape) := extend ((twice s.sampling.radius ||| 1)%2^32)

theorem tables_eq (h : s.Valid) : tables s = 2*s.count+4 := by
  have := h.towers
  rw [tables,twice,Nat.shiftLeft_eq,Nat.mul_comm s.count,show (2:ℕ)^1=2 from rfl,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),extend_eq (by omega)]

theorem codeWidth_eq (h : s.Valid) : codeWidth s = width s := by
  have := h.sampling.radius
  have eq := (Nat.two_pow_add_eq_or_of_lt (i:=1) (by decide : 1 < (2:ℕ)^1) s.sampling.radius).symm
  rw [codeWidth,twice,Nat.shiftLeft_eq,Nat.mul_comm s.sampling.radius,
    Nat.mod_eq_of_lt (show 2^1*s.sampling.radius < 2^32 by omega),
    eq,Nat.mod_eq_of_lt (by omega),extend_eq (by omega)]
  rfl

theorem Valid.n32 (h : q.Valid) : q.s.n < 2^32 := by have := h.shape.n_le; omega
theorem Valid.c32 (h : q.Valid) : q.s.count < 2^32 := by have := h.shape.towers; omega
theorem Valid.w32 (h : q.Valid) : q.s.width < 2^32 := by have := h.shape.width_le; omega
theorem Valid.a32 (h : q.Valid) : q.tower < 2^32 := h.tower.trans h.c32
theorem Valid.r32 (h : q.Valid) : q.s.sampling.radius < 2^32 := by
  have := h.shape.sampling.radius
  omega

theorem Valid.ta32 (h : q.Valid) : q.s.sampling.publicTrials < 2^32 :=
  h.shape.sampling.vals _ (by simp [Sampling.fields])

theorem Valid.tt32 (h : q.Valid) : q.s.sampling.secretTrials < 2^32 :=
  h.shape.sampling.vals _ (by simp [Sampling.fields])

theorem Valid.public32 (h : q.Valid) : q.publicCount < 2^64 :=
  (Nat.mul_lt_mul_of_lt_of_lt h.shape.m_range.2 h.n32).trans_le (by decide)

theorem Valid.width32 (h : q.Valid) : width q.s < 2^32 := by
  have := h.shape.sampling.radius
  unfold width
  omega

def visits (q : Args) := (wide q.s.width q.s.m*q.s.n)%2^64

theorem Valid.visits_eq (h : q.Valid) : q.visits = q.count := by
  have lt := h.shape.temp_range.2
  rw [visits,wide_eq h.w32 h.shape.m_range.2,Nat.mul_comm q.s.width,Nat.mul_assoc]
  unfold Shape.cells at lt
  exact Nat.mod_eq_of_lt (by omega)

def indexCode (q : Args) (i : ℕ) :=
  let j := ((i/q.s.n*extend q.s.count)%2^64+extend q.tower)%2^64
  ((j*q.s.n)%2^64+i%q.s.n)%2^64

def baseCode (q : Args) (i : ℕ) :=
  (q.indexCode i*extend q.s.sampling.publicTrials)%2^64

def tailCode (q : Args) (i : ℕ) :=
  let base := ((q.s.n*q.s.m*extend q.s.sampling.publicTrials)%2^64*q.s.count)%2^64
  (base+(i*extend q.s.sampling.secretTrials)%2^64)%2^64

theorem Valid.index_eq (h : q.Valid) (hi : i < q.publicCount) : q.indexCode i = q.publicIndex i := by
  have bound := h.public_bound hi
  have pos := h.shape.sampling.publicTrials
  have lt := h.shape.keyTape
  have le := Nat.le_mul_of_pos_right (q.publicIndex i) pos
  simp only [indexCode,extend_eq h.c32,extend_eq h.a32,Nat.mod_add_mod,Nat.mod_mul_mod]
  unfold publicStart at bound
  exact Nat.mod_eq_of_lt (show q.publicIndex i < 2^64 by omega)

theorem Valid.base_eq (h : q.Valid) (hi : i < q.publicCount) : q.baseCode i = q.publicStart i := by
  have := h.public_bound hi
  have := h.shape.keyTape
  rw [baseCode,h.index_eq hi,extend_eq h.ta32]
  exact Nat.mod_eq_of_lt (show q.publicStart i < 2^64 by omega)

theorem Valid.tail_eq (h : q.Valid) (hi : i < q.count) : q.tailCode i = secretStart q.s i := by
  have := secret_bound hi
  have := h.shape.keyTape
  simp only [tailCode,extend_eq h.ta32,extend_eq h.tt32,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt (show secretStart q.s i < 2^64 by omega)

def tableOffset (s : Shape) := ((((s.n <<< 4)%2^64+16)%2^64)*tables s)%2^64
def wideOffset (s : Shape) := (((wide s.n 16+16)%2^64)*tables s)%2^64

theorem offset_le (h : s.Valid) : s.row < 2^64 := by
  have := h.keySize
  unfold Shape.keyBytes Shape.bound at this
  omega

theorem tableOffset_eq (h : s.Valid) : tableOffset s = s.row := by
  simp only [tableOffset,tables_eq h,Nat.shiftLeft_eq,Nat.mod_mul_mod,Nat.mod_add_mod]
  rw [show (s.n*2^4+16)*(2*s.count+4) = s.row by unfold Shape.row Shape.rootsSize; ring]
  exact Nat.mod_eq_of_lt (offset_le h)

theorem wideOffset_eq (h : s.Valid) : wideOffset s = s.row := by
  have := h.n_le
  rw [wideOffset,wide_eq (by omega) (by decide),tables_eq h,Nat.mod_mul_mod]
  rw [show (s.n*16+16)*(2*s.count+4) = s.row by unfold Shape.row Shape.rootsSize; ring]
  exact Nat.mod_eq_of_lt (offset_le h)

def statusCode (s : Shape) (key c : ℕ) :=
  let left := ((s.n*extend s.dim)%2^64*c)%2^64
  let right := ((s.n*extend s.width)%2^64*s.dim)%2^64
  let size := ((((right+left)%2^64) <<< 3)%2^64)
  ((((key+tableOffset s)%2^64+size)%2^64)+8)%2^64

theorem Valid.status_eq (h : q.Valid) (lt : q.key+q.s.keyStatus < 2^64) :
    statusCode q.s q.key q.s.count = q.key+q.s.keyStatus := by
  simp only [statusCode,tableOffset_eq h.shape,extend_eq h.shape.dim,extend_eq h.w32,
    Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [← Nat.mod_eq_of_lt lt]
  congr 1
  unfold Shape.keyStatus Shape.bound Shape.coords Shape.cells
  ring

def pubAddress (q : Args) (i : ℕ) := ptr ((wideOffset q.s+q.key)%2^64) (q.publicIndex i) 3

theorem Valid.pub_eq (h : q.Valid) (lt : q.key+q.s.row+8*q.publicIndex i < 2^64) :
    q.pubAddress i = q.key+q.s.row+8*q.publicIndex i := by
  rw [pubAddress,wideOffset_eq h.shape,Nat.add_comm q.s.row,
    Nat.mod_eq_of_lt (by omega),ptr_eq lt]
  rfl

def source (s : Shape) (key : ℕ) :=
  let size := ((((extend s.dim*s.n)%2^64*s.count)%2^64) <<< 3)%2^64
  ((tableOffset s+key)%2^64+size)%2^64

def destination (s : Shape) (key : ℕ) :=
  let size := (((wide s.dim s.n*extend s.count)%2^64) <<< 3)%2^64
  ((wideOffset s+key)%2^64+size)%2^64

def second (s : Shape) (key : ℕ) :=
  let size := (((wide s.width s.n*s.m)%2^64) <<< 2)%2^64
  (destination s key+size)%2^64

theorem source_eq (h : s.Valid) (lt : key+s.secret 0 < 2^64) : source s key = key+s.secret 0 := by
  simp only [source,tableOffset_eq h,extend_eq h.dim,Nat.shiftLeft_eq,Nat.mod_add_mod,
    Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [← Nat.mod_eq_of_lt lt]
  congr 1
  unfold Shape.secret Shape.coords
  ring

theorem Valid.destination_eq (h : q.Valid) (lt : q.key+q.s.secret 0 < 2^64) :
    destination q.s q.key = q.key+q.s.secret 0 := by
  rw [destination,wideOffset_eq h.shape,wide_eq h.shape.dim h.n32,extend_eq h.c32]
  simp only [Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [← Nat.mod_eq_of_lt lt]
  congr 1
  unfold Shape.secret Shape.coords
  ring

theorem Valid.second_eq (h : q.Valid) (lt : q.key+q.s.secret 1 < 2^64) :
    second q.s q.key = q.key+q.s.secret 1 := by
  have e := q.lower_end
  rw [second,h.destination_eq (by omega),wide_eq h.w32 h.n32]
  simp only [Nat.shiftLeft_eq,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [← Nat.mod_eq_of_lt lt]
  congr 1
  unfold Shape.secret Shape.coords Shape.cells
  ring

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
