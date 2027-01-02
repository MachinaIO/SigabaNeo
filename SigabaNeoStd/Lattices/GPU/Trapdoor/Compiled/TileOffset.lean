import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileRow

/-! # Source and target offsets of a lane's four coefficients -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def viewOffset (b : Plan) (c ptr i : ℕ) :=
  let x := (b.stride*b.number c%2^64+ptr)%2^64
  let y := (x+b.stride*0%2^64)%2^64
  IntOp.disp ((y+b.w*i%2^64)%2^64)

def advanceIndex (b : Plan) (i : ℕ) := (i+b.m)%2^32
def inputIndex (x : ℕ) := extend ((x+0)%2^32)
def addr (i : ℕ) := 1024+4*i
def atShared (x : ℕ) := ofInt 32 ((x:ℤ)+0)
def scaledOffset (i : ℕ) := (i <<< 2)%2^32
def plus (x y : ℕ) := (x+y)%2^32

theorem advanceIndex_eq (h : b.Tiled κ) (a : b.Lane) (hk : k+1 < 4) :
    advanceIndex b (idx b a k) = idx b a (k+1) := by
  have le := (idx_lt h a hk).trans h.n32
  rw [advanceIndex,idx_next,Nat.mod_eq_of_lt le]

theorem plus_eq {x y z : ℕ} (eq : x+y = z) (lt : z < 2^32) : plus x y = z := by
  rw [plus,eq,Nat.mod_eq_of_lt lt]

theorem inIndex_eq (h : b.Tiled κ) (hi : i < b.n) (eq : j = i) : inputIndex j = i := by
  rw [inputIndex,eq,Nat.add_zero,Nat.mod_eq_of_lt (hi.trans h.n32),extend_eq (hi.trans h.n32)]

theorem viewOffset_eq (h : b.Tiled κ) {p : ℕ} (eq : j = i)
    (lim : b.stride*b.number c+p+4*i < 2^64) :
    viewOffset b c p j = b.stride*b.number c+p+4*i := by
  dsimp only [viewOffset]
  simp only [Nat.mod_add_mod,Nat.add_mod_mod,eq,h.four,Nat.mul_zero,Nat.zero_mod,
    Nat.add_zero,Nat.mod_eq_of_lt lim,disp_eq lim]

theorem Ready.atInput (u : Ready κ b d heap t.1) (hi : i < b.n) (eq : j = i) :
    Load ((b.fast κ heap).env t) (d.read b) (b.fast κ heap).init .generic 4
      (viewOffset b t.1 (b.limb t.1).src j) (d.src i) :=
  byLoad (u.input hi) (viewOffset_eq u.h eq (u.src_lt hi))

theorem atSource (h : b.Valid) (c : b.Index) (i : ℕ) (hi : i ≤ 32) :
    ofInt 64 ((↑(b.recBase c+808:ℕ):ℤ) + ((i:ℤ)-808)) = b.recBase c+i := by
  have := h.z16 c
  exact paramShift (by omega) (by unfold Plan.recBase;omega)

theorem atTarget (h : b.Valid) (c : b.Index) (i : ℕ) (hi : i ≤ 32) :
    ofInt 64 ((↑(b.recBase c+808:ℕ):ℤ) + ((i:ℤ)-40)) = b.recBase c+768+i := by
  have := h.z16 c
  exact paramShift (by omega) (by unfold Plan.recBase;omega)

theorem scaledOffset_eq (hi : i < 8192) : scaledOffset i = 4*i := by
  rw [scaledOffset,Nat.shiftLeft_eq]; omega

theorem addr_lt (hi : i < 8192) : addr i < 2^32 := by unfold addr;omega

theorem atShared_eq (hi : i < 8192) (eq : j = addr i) : atShared j = addr i := by
  rw [eq]
  exact byZero (addr_lt hi)

theorem fromBase {x : ℕ} (hx : x = 1024) (hi : i < 8192) :
    plus x (scaledOffset i) = addr i :=
  plus_eq (by rw [hx,scaledOffset_eq hi];rfl) (addr_lt hi)

theorem adjacentAddr (b : Plan) (a : b.Lane) (hi : idx b a (k+1) < 8192) {x y : ℕ}
    (hx : x = addr (idx b a k)) (hy : y = 4*b.m) :
    plus x y = addr (idx b a (k+1)) := by
  refine plus_eq ?_ (addr_lt hi)
  rw [hx,hy,← idx_next,addr,addr]
  omega

def item (b : Plan) (c : ℕ) (a : b.Lane) (k : ℕ) := cell c (idx b a k)
def stripe (b : Plan) (c : ℕ) (a : b.Lane) (l : Loc) := ∃ k < 4, item b c a k l

theorem readFree (h : b.Tiled κ) (a : b.Lane) (hk : k < 4)
    (l : Loc) (w : item b i a k l) : ¬d.read b l :=
  sharedFree (by have := idx_lt h a hk; omega) _ w

theorem Ready.putInput (u : Ready κ b d heap t.1) (hk : k < 4) {x y : ℕ}
    (hx : x = addr (idx b t.2 k)) (hy : y = startRow b d κ (idx b t.2 k)) :
    Store ((b.fast κ heap).env t) (firstBuffer b d κ heap) (.sp .shared) 4
      (atShared x) y (item b t.1 t.2 k) := by
  have hi := idx_lt u.h t.2 hk
  have a := filled (b.fast κ heap).init b d t.1 (startRow b d κ)
  exact byStore (a.write (t:=t) u.h hi (initial_small _ _ _))
    (atShared_eq (by have := u.h.hi;omega) hx) hy

theorem Ready.atRoot (u : Ready κ b d heap t.1) (hi : i < b.n) (eq : j = i)
    (same : ∀ l, d.tables b l → (b.fast κ heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .global) 4
      (IntOp.disp ((b.table t.1+IntOp.wide j 8)%2^64)) (root d.toRow i) :=
  byLoad (u.low (i:=i) (by omega) same ok) (u.rootOffset hi eq)

theorem Ready.atFactor (u : Ready κ b d heap t.1) (hi : i < b.n) (eq : j = i)
    (same : ∀ l, d.tables b l → (b.fast κ heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    Load ((b.fast κ heap).env t) R M (.sp .global) 4
      (ofInt 64 ((↑((b.table t.1+8*b.n+IntOp.wide j 8)%2^64:ℕ):ℤ)+4))
      (factor d.toRow b.n i) :=
  byLoad (u.high (i:=b.n+i) (by omega) same ok) (u.factorOffset hi eq)

theorem Ready.forward (u : Ready false b d heap c) (hi : i < b.n) :
    single 32 (narrow (d.src i)) (root d.toRow i) (factor d.toRow b.n i) (d.p%2^32) =
      startRow b d false i := by
  rw [narrow_eq (u.source_lt hi)]
  exact rev_root d (u.source_lt hi) (u.factor_lt hi)

theorem Ready.inverse (u : Ready true b d heap c) (hi : i < b.n) :
    d.src i = startRow b d true i := (Nat.mod_eq_of_lt (u.source_lt hi)).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
