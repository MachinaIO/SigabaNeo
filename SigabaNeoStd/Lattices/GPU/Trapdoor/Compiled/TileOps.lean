import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePlan
import SigabaNeoStd.GPU.PTX.Block.TransferPath

/-! # The shared-memory butterfly instructions and unsigned subtractions -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


local notation "L" => (2^32 : ℕ)

variable {p x y z u w addr dst : ℕ} {sp : Win}

theorem byLoad (h : Load e R M sp w dst x) (ha : addr = dst) : Load e R M sp w addr x :=
  ha.symm ▸ h

theorem byStore (h : Store e M sp w dst y W) (ha : addr = dst) (hx : x = y) :
    Store e M sp w addr x W := by rw [ha,hx]; exact h

theorem byZero (hx : x < L) : ofInt 32 ((x:ℤ)+0) = x := by
  rw [Int.add_zero,asNat,Nat.mod_eq_of_lt hx]

def sumOp (p x y : ℕ) := correct 32 ((y+x)%L) p
def diffOp (p x y : ℕ) :=
  let t := choose p 0 (ltU 32 x y)
  (t+AluOp.apply (.sub 32) [x,y])%L

def revOp (p x y : ℕ) :=
  let t := choose p 0 (ltU 32 x y)
  (AluOp.apply (.sub 32) [x,y]+t)%L

def mulOp (a x sh p : ℕ) :=
  let q := AluOp.apply (.mulHi 32 false) [a,sh]
  let r := AluOp.apply (.sub 32)
    [AluOp.apply (.mulLo 32) [a,x], AluOp.apply (.mulLo 32) [q,p]]
  correct 32 r p

theorem sum_eq (hp : p < L) (x y : ℕ) : sumOp p x y = sum32 p x y :=
  correct_eq (Nat.mod_lt _ (by decide : 0 < L)) hp

theorem diff_eq (hx : x < L) (hy : y < L) (p : ℕ) : diffOp p x y = sub32 p x y := by
  dsimp only [diffOp,sub32]
  rw [ltU_eq hx hy,choose_eq,wrap_sub _ _ (by omega)]
  simp only [decide_eq_true_eq]

theorem rev_eq (hx : x < L) (hy : y < L) (p : ℕ) : revOp p x y = sub32 p x y := by
  rw [← diff_eq hx hy,revOp,diffOp,Nat.add_comm]

theorem mul_eq (hx : x < L) (hz : z < L) (hp : p < L) (y : ℕ) :
    mulOp x y z p = Transform.shoupWord L L p x y z := by
  rw [← single_eq hx hz hp]
  dsimp only [mulOp,single]
  rw [show AluOp.apply (.mulLo 32) [x,y] = AluOp.apply (.mulLo 32) [y,x] by
    change x*y%L = y*x%L
    rw [Nat.mul_comm]]

theorem res_lt (x : ℕ) : x%L < L := Nat.mod_lt _ (by decide)

theorem product_lt (d : Job) (n a i : ℕ) : times32 d.toRow n a i < L := res_lt _
theorem plus_lt (p x y : ℕ) : sum32 p x y < L := res_lt _
theorem minus_lt (p x y : ℕ) : sub32 p x y < L := res_lt _

theorem mul_root (d : Job) (hx : x < L) (hz : factor d.toRow b.n i < L) :
    mulOp x (root d.toRow i) (factor d.toRow b.n i) (d.p%L) = times32 d.toRow b.n x i :=
  mul_eq hx hz (res_lt _) _

theorem rev_root (d : Job) (hx : x < L) (hz : factor d.toRow b.n i < L) :
    single 32 x (root d.toRow i) (factor d.toRow b.n i) (d.p%L) = times32 d.toRow b.n x i :=
  single_eq hx hz (res_lt _) _

theorem sub_eq (hx : x < L) (hy : y ≤ x) :
    AluOp.apply (.sub 32) [x,y] = x-y := by
  rw [wrap_sub _ _ (by omega),show x+L-y = x-y+L by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem signed_eq (hx : x < L) (hy : y < L) :
    AluOp.apply (.setp .eq 32 true) [x,y] = bit (decide (x = y)) := by
  have e : Cmp.eq.on 32 true x y = decide (x = y) := by
    rw [Bool.eq_iff_iff,signed32 hx hy,decide_eq_true_eq]
  exact congrArg bit e

theorem signed_ne (hx : x < L) (hy : y < L) :
    AluOp.apply (.setp .ne 32 true) [x,y] = bit (decide (x ≠ y)) := by
  change bit (Cmp.ne.on 32 true x y) = _
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Cmp.on,ite_true,Cmp.test,bne_iff_ne,decide_eq_true_eq,toInt,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  split_ifs <;> omega

theorem window (t : b.Tiles) :
    ((b.fast κ heap).env t).window + 1024 = 1024 := by
  change (b.native κ heap).clusters.rank t.1 * Lachesis.PTX.ctaSharedWindow + 1024 = 1024
  rw [rank_zero _ rfl,Nat.zero_mul]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
