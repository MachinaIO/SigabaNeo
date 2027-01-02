import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePlan

/-! # The coefficient row and the two half-length tables in shared memory -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def bank (b : Plan) (d : Job) (v : ℕ → ℕ) (i : ℕ) :=
  if i < b.n then v i
  else if i < b.n/2+b.n then root d.toRow (2*(i-b.n))
  else factor d.toRow b.n (2*(i-(b.n/2+b.n)))

def buffer (b : Plan) (d : Job) (v : ℕ → ℕ) (M : Mem) :=
  SharedArray.fill M name b.count 4 (2*b.n) (fun _ => bank b d v)

def contents (b : Plan) (d : Job) (c : b.Index) (v : ℕ → ℕ) (M : Mem) :=
  SharedArray.Holds M name c 4 (2*b.n) (bank b d v)

theorem filled (M : Mem) (b : Plan) (d : Job) (c : b.Index) (v : ℕ → ℕ) :
    contents b d c v (buffer b d v M) := SharedArray.filled c.isLt

theorem keep_read (v : ℕ → ℕ) (l : Loc) (a : d.read b l) :
    M l = buffer b d v M l :=
  (SharedArray.outside (by decide : 0 < 4) (fun _ _ x => area_read x a)).symm

theorem keep_tables (v w : ℕ → ℕ) (l : Loc) (h : tables b c l) :
    buffer b d v M l = buffer b d w M l := by
  obtain ⟨i,lo,hi,j,hj,rfl⟩ := h
  rw [filled M b d c v i hi j hj,filled M b d c w i hi j hj]
  simp only [bank,ite_eq_right (not_lt.mpr lo)]

theorem bank_value (b : Plan) (d : Job) (v : ℕ → ℕ) (hi : i < b.n) :
    bank b d v i = v i := ite_eq_left hi

theorem bank_root (d : Job) (v : ℕ → ℕ) (hi : i < b.n/2) :
    bank b d v (i+b.n) = root d.toRow (2*i) := by
  rw [bank,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]

theorem bank_factor (d : Job) (v : ℕ → ℕ) (i : ℕ) :
    bank b d v (i+(b.n/2+b.n)) = factor d.toRow b.n (2*i) := by
  rw [bank,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

namespace contents

theorem value (a : contents b d t.1 v M) (h : b.Tiled κ) (hi : i < b.n) (hv : Small v)
    (ok : ∀ l, cell t.1 i l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .shared) 4 (1024+4*i) (v i) := by
  have le : i < 2*b.n := by omega
  have eq := bank_value b d v hi
  rw [← eq]
  exact SharedArray.Holds.read a le (location h t le) ok (eq.symm ▸ hv i)

theorem put (a : contents b d t.1 v N) (h : b.Tiled κ) (hi : i < 2*b.n)
    {z : ℕ} (eq : bank b d v i = z%2^32) :
    Store ((b.fast κ heap).env t) N (.sp .shared) 4 (1024+4*i) z (cell t.1 i) :=
  SharedArray.Holds.write a hi (location h t hi) eq

theorem write (a : contents b d t.1 v N) (h : b.Tiled κ) (hi : i < b.n) (hv : Small v) :
    Store ((b.fast κ heap).env t) N (.sp .shared) 4 (1024+4*i) (v i) (cell t.1 i) :=
  a.put h (by omega) ((bank_value _ _ _ hi).trans (Nat.mod_eq_of_lt (hv i)).symm)

theorem getRoot (a : contents b d t.1 v M) (h : b.Tiled κ) (hi : i < b.n/2)
    (ok : ∀ l, tables b t.1 l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .shared) 4 (1024+4*(i+b.n)) (root d.toRow (2*i)) := by
  have le : i+b.n < 2*b.n := by omega
  rw [← bank_root d v hi]
  refine SharedArray.Holds.read a le (location h t le)
    (fun _ x => ok _ ⟨_,by omega,le,x⟩) ?_
  rw [bank_root d v hi]
  exact Nat.mod_lt _ (by decide : 0 < (2:ℕ)^32)

theorem getFactor (a : contents b d t.1 v M) (h : b.Tiled κ) (hi : i < b.n/2)
    (bound : factor d.toRow b.n (2*i) < 2^32) (ok : ∀ l, tables b t.1 l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .shared) 4 (1024+4*(i+(b.n/2+b.n)))
      (factor d.toRow b.n (2*i)) := by
  have le : i+(b.n/2+b.n) < 2*b.n := by omega
  rw [← bank_factor (b:=b) d v i]
  refine SharedArray.Holds.read a le (location h t le)
    (fun _ x => ok _ ⟨_,by omega,le,x⟩) ?_
  rwa [bank_factor]

end contents

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
