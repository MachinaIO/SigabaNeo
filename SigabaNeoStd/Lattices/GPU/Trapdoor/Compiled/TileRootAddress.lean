import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileHeader
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileMemory

/-! # Addresses of the two interleaved twiddle loads of a lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def sh (x o j : ℕ) := ofInt 32 ((↑((x+((((o+j)%2^32) <<< 2)%2^32))%2^32:ℕ):ℤ)+0)
def twoIdx (i : ℕ) := (i <<< 1)%2^32

theorem sh_eq {x o j : ℕ} (hx : x = 1024) (h : o+j < 8192) :
    sh x o j = 1024+4*(o+j) := by
  rw [sh,hx,Int.add_zero,asNat,Nat.shiftLeft_eq]
  omega

theorem sharedFree (hi : i < 2*b.n) (l : Loc) (h : cell k i l) : ¬d.read b l :=
  area_read (k:=k) ⟨i,hi,h⟩

def pairCells (b : Plan) (c i : ℕ) (l : Loc) :=
  cell c (i+b.n) l ∨ cell c (i+(b.n/2+b.n)) l

def copied (b : Plan) (c : ℕ) (a : b.Lane) (l : Loc) :=
  cell c (a.val+b.n) l ∨ cell c (a.val+(b.n/2+b.n)) l ∨ pairCells b c (a.val+b.m) l

def next (b : Plan) (a : b.Lane) := (b.m+a.val)%2^32

theorem next_eq (h : b.Tiled κ) (a : b.Lane) : next b a = a.val+b.m := by
  have := h.sizeOf
  rw [next,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]

theorem notLast (h : b.Tiled κ) (a : b.Lane) :
    taken (geU 32 (next b a) (b.n/2)) = false := by
  have := h.hi
  have := h.exact
  rw [next_eq h,geU_eq (by omega) (by omega),taken_bit,decide_eq_false (by omega)]

theorem Ready.rootOffset (u : Ready κ b d heap c) (hi : i < b.n) (eq : k = i) :
    IntOp.disp ((b.table c+IntOp.wide k 8)%2^64) = b.table c+8*i := by
  have := u.table_lt (show i < 2*b.n+2 by omega)
  rw [eq,wide_eq (hi.trans u.h.n32) (by decide),Nat.mul_comm i,
    Nat.mod_eq_of_lt (by omega),disp_eq (by omega)]

theorem Ready.factorOffset (u : Ready κ b d heap c) (hi : i < b.n) (eq : k = i) :
    ofInt 64 ((↑((b.table c+8*b.n+IntOp.wide k 8)%2^64:ℕ):ℤ)+4) = b.table c+8*(b.n+i)+4 := by
  have := u.table_lt (show b.n+i < 2*b.n+2 by omega)
  rw [eq,wide_eq (hi.trans u.h.n32) (by decide),Nat.mod_eq_of_lt (by omega)]
  exact paramShift (by omega) this

def startRow (b : Plan) (d : Job) (κ : Bool) := initialRow d.toRow b.n κ

def firstBuffer (b : Plan) (d : Job) (κ : Bool) (heap : List Alloc) :=
  buffer b d (startRow b d κ) (b.fast κ heap).init

theorem Ready.tablePair (u : Ready κ b d heap t.1) (hi : i < b.n/2) (eq : k = i) :
    let e := (b.fast κ heap).env t
    let M := (b.fast κ heap).init
    let N := firstBuffer b d κ heap
    let j := twoIdx k
    Load e (d.read b) M (.sp .global) 8 (IntOp.disp ((b.table t.1+IntOp.wide j 8)%2^64))
      (d.roots (2*i)) ∧
    Store e N (.sp .shared) 4 (sh (e.window+1024) k b.n) (d.roots (2*i))
      (cell t.1 (i+b.n)) ∧
    (∀ l, cell t.1 (i+b.n) l → ¬d.read b l) ∧
    Load e (d.read b) M (.sp .global) 4
      (ofInt 64 ((↑((b.table t.1+8*b.n+IntOp.wide j 8)%2^64:ℕ):ℤ)+4))
      (factor d.toRow b.n (2*i)) ∧
    Store e N (.sp .shared) 4 (sh (e.window+1024) k (b.n/2+b.n))
      (factor d.toRow b.n (2*i)) (cell t.1 (i+(b.n/2+b.n))) ∧
    (∀ l, cell t.1 (i+(b.n/2+b.n)) l → ¬d.read b l) := by
  have top := u.h.hi
  have lt : 2*i < b.n := by omega
  have je : twoIdx k = 2*i := by rw [twoIdx,Nat.shiftLeft_eq,eq]; omega
  have a := filled (b.fast κ heap).init b d t.1 (startRow b d κ)
  have e₁ := sh_eq (window (κ:=κ) (heap:=heap) t) (o:=k) (j:=b.n) (by omega)
  have e₂ := sh_eq (window (κ:=κ) (heap:=heap) t) (o:=k) (j:=b.n/2+b.n) (by omega)
  rw [eq] at e₁ e₂
  subst k
  refine ⟨byLoad (u.get64 (t:=t) (i:=2*i) (by omega)) (u.rootOffset lt je),
    byStore (a.put (t:=t) u.h (i:=i+b.n) (by omega) ?_) e₁ rfl,
    sharedFree (by omega),byLoad (u.high (t:=t) (i:=b.n+2*i) (by omega)
      (fun _ _ => rfl) tableRead) (u.factorOffset lt je),
    byStore (a.put (t:=t) u.h (i:=i+(b.n/2+b.n)) (by omega) ?_) e₂ rfl,
    sharedFree (by omega)⟩
  · exact bank_root d _ hi
  · exact (bank_factor d _ _).trans (Nat.mod_eq_of_lt (u.factor_lt lt)).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
