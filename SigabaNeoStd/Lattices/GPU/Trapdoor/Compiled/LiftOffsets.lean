import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane

/-! # The two compiler-selected widths for projecting a plane index -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift

open PtxSym.Block.Scalar.IntOp Lachesis Plane

variable {s : Shape} {i k dst : ℕ}

theorem split_wide (h : s.Valid) (hi : i < 2^64) :
    quot 64 i (extend s.n) = i/s.n ∧ rest 64 i (extend s.n) = i%s.n := by
  have hn := h.n_le
  rw [extend_eq (by omega)]
  exact ⟨quot_eq hi (by omega),rest_eq hi (by omega)⟩

theorem split_narrow (h : s.Valid) (hi : i < 2^32) :
    extend (quot 32 (narrow i) (narrow (extend s.n))) = i/s.n ∧
    extend (rest 32 (narrow i) (narrow (extend s.n))) = i%s.n := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  rw [extend_eq hn,narrow_eq hn,narrow_eq hi,quot_eq hi hn,rest_eq hi hn,
    extend_eq ((Nat.div_le_self ..).trans_lt hi),extend_eq ((Nat.mod_le ..).trans_lt hi)]
  exact ⟨rfl,rfl⟩

def projected (n q r : ℕ) :=
  let stride := extend ((narrow (extend n) <<< 1)%2^32)
  ((q*stride)%2^64+r)%2^64

theorem projected_eq (h : s.Valid) (hi : i < s.coords) :
    projected s.n (i/s.n) (i%s.n) = cell s.n 2 i 0 := by
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have ht : 2*s.n < 2^32 := by have := h.n_le; omega
  have bound := cell_lt (dim:=s.dim) h.n_pos hi (by decide : 0 < 2)
  rw [first,Nat.mul_assoc,← Shape.coords] at bound
  have := h.coords_range
  rw [projected,extend_eq hn,narrow_eq hn,Nat.shiftLeft_eq,Nat.mul_comm s.n,
    show (2:ℕ)^1=2 by decide,Nat.mod_eq_of_lt ht,extend_eq ht,
    Nat.mod_eq_of_lt (show i/s.n*(2*s.n) < 2^64 by omega),
    Nat.mod_eq_of_lt (show i/s.n*(2*s.n)+i%s.n < 2^64 by omega),first]

def second (s : Shape) (dst : ℕ) :=
  let span := (((s.stride*s.n)%2^64) <<< 2)%2^64
  (span+dst)%2^64

theorem second_eq (h : s.Valid) (hd : dst+4*(s.stride*s.n) < 2^64) :
    second s dst = dst+4*(s.stride*s.n) := by
  have hs := ShapeFields.stride_lt h
  rw [second,Nat.mod_eq_of_lt (show s.stride*s.n < 2^64 by omega),Nat.shiftLeft_eq,
    Nat.mul_comm _ (2^2),show (2:ℕ)^2=4 by decide,
    Nat.mod_eq_of_lt (show 4*(s.stride*s.n) < 2^64 by omega),Nat.add_comm _ dst,Nat.mod_eq_of_lt hd]

theorem upper_ptr (h : s.Valid) (hd : dst+4*(s.stride*s.n)+4*k < 2^64) :
    ptr (second s dst) k 2 = dst+4*(s.stride*s.n)+4*k := by
  rw [second_eq h (by omega)]
  exact ptr_eq hd

theorem upper_next (h : s.Valid) (hd : dst+4*(s.stride*s.n)+4*(k+s.n) < 2^64) :
    ptr (second s dst) ((k+extend s.n)%2^64) 2 = dst+4*(s.stride*s.n)+4*(k+s.n) := by
  have hn := h.n_le
  rw [extend_eq (by omega),Nat.mod_eq_of_lt (show k+s.n < 2^64 by omega)]
  exact upper_ptr h hd

theorem lower_next (h : s.Valid) (hd : dst+4*(k+s.n) < 2^64) :
    ptr ((dst+((k <<< 2)%2^64))%2^64) (extend s.n) 2 = dst+4*(k+s.n) := by
  have hn := h.n_le
  rw [extend_eq (by omega),Nat.shiftLeft_eq,Nat.mul_comm k,show (2:ℕ)^2=4 by decide,
    Nat.mod_eq_of_lt (show 4*k < 2^64 by omega),
    Nat.mod_eq_of_lt (show dst+4*k < 2^64 by omega),ptr_eq (by omega)]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift
