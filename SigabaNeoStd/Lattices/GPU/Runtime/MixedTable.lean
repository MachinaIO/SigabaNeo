import SigabaNeoStd.Lattices.GPU.Runtime.MixedRound
import SigabaNeoStd.Lattices.GPU.Runtime.Transfers
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation

namespace SigabaNeo.Lattices.GPU.Runtime.Mixed
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)

/-! The planner packs a triple for each source limb. Groups refer to
contiguous slices of the same table, which can carry independent scales. -/
structure Entry where
  index : ℕ
  factor : ℕ
  inverse : ℕ

def Entry.word (e : Entry) (j : ℕ) :=
  if j = 0 then e.index else if j = 1 then e.factor%B else e.inverse%B

def table (src : ℕ → Entry) (n : ℕ) :=
  List.ofFn fun i : Fin (n*3) => (src (i.val/3)).word (i.val%3)

def series (s : Shape) (xs : ℕ → ℕ) (src : ℕ → Entry) (start base : ℕ) : Series where
  q k := s.modulus (src (k+start)).index
  raw k := s.atWord xs ((src (k+start)).index*s.degree+base)
  factor k := (src (k+start)).factor%B
  inv k := (src (k+start)).inverse%B

variable {src : ℕ → Entry} {xs : ℕ → ℕ} {i j k n m b l u x d : ℕ}
  {s : Shape} {args : List ℕ} {F : Series}

theorem table_at (src : ℕ → Entry) (hi : i < n) (hj : j < 3) :
    (table src n)[3*i+j]? = some ((src i).word j) := by
  rw [mul_comm 3 i]
  have b := Coord.pack hi hj
  simp only [table,List.getElem?_ofFn,dite_eq_left b,Coord.packedDiv _ hj,Coord.packedMod _ hj]

theorem regional {xs ys zs : List ℕ} (size : xs.length = k)
    (e : ys[i]? = some x) : (xs ++ ys ++ zs)[k+i]? = some x := by
  have b := (List.getElem?_eq_some_iff.mp e).choose
  rw [List.getElem?_append_left (by rw [List.length_append];omega),
    List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left,e]

theorem packed (head tail : List ℕ) (src : ℕ → Entry) (hi : i < n) (hj : j < 3) :
    (head ++ table src n ++ tail)[head.length+(3*i+j)]? = some ((src i).word j) :=
  regional rfl (table_at src hi hj)

def slot (ptr origin i : ℕ) := plus ptr (scaled (plus (low i 3) origin) 3)

theorem slot_eq (ptr l : ℕ) (col : u = (9+3*l+n+3*b)%B) (i j : ℕ) :
    offset (slot ptr u i) (8*j) = offset ptr (8*(9+3*l+(n+(3*(i+b)+j)))) := by
  simp only [slot,col,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

variable {a : ℕ} {p : Invocation a} {L : PtxHeapLayout a 1}
  {e : Env Reg Loc} {R : Loc → Prop} {M : Mem} {head tail : List ℕ}

theorem lookup (r : Source p L e M R) (params : p.params = s.params (head ++ table src m ++ tail))
    (col : u = (9+3*s.limbs+head.length+3*b)%B) (hi : i+b < m) (hj : j < 3)
    (bound : (src (i+b)).word j < B) :
    Load e R M (.sp .global) 8 (offset (slot L.paramsAddr u i) (8*j))
      ((src (i+b)).word j) :=
  move (r.arg params (packed head tail src hi hj) bound) (slot_eq _ _ col _ _)

theorem address (poly : i < s.polys) (limb : l < s.limbs) (pos : j < s.degree) :
    l*s.degree+(i*s.stride+j) < s.count := by
  rw [show l*s.degree+(i*s.stride+j) = (i*s.limbs+l)*s.degree+j by
    unfold Shape.stride;ring,Shape.count,Shape.stride,mul_comm s.degree,← mul_assoc]
  exact Coord.pack (Coord.pack poly limb) pos

theorem moduli (v : s.Valid) (h : i < s.limbs) : 0 < s.modulus i ∧ s.modulus i ≤ B :=
  ⟨lt_of_lt_of_le (by decide : 0 < 2) (v.moduli i h).1,(v.moduli i h).2.trans v.limit⟩

theorem series_ok (v : s.Valid) (indices : ∀ j < n, (src (j+b)).index < s.limbs) :
    (series s xs src b d).Positive n :=
  fun j hj => (moduli v (indices j hj)).1


end SigabaNeo.Lattices.GPU.Runtime.Mixed
