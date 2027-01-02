import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSteps

/-! # From a butterfly number to two addresses and a twiddle index -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Plan.posAt (b : Plan) (j i : ℕ) := position (b.gap j) i
def Plan.pairPtr (b : Plan) (c : b.Index) (j i : ℕ) (a : Bool) :=
  b.dst c+b.w*b.posAt j i a
def Plan.expAt (b : Plan) (j i : ℕ) := exponent b.n (b.gap j) i
def Job.value (d : Job) (b : Plan) (j i : ℕ) (a : Bool) :=
  d.stages b.w b.n b.inv j (b.posAt j i a)
def Job.weighted (d : Job) (b : Plan) (j i : ℕ) :=
  if b.inv then d.twist b.n (d.value b j i true) (b.expAt j i) else d.value b j i true
def Job.difference (d : Job) (b : Plan) (j i : ℕ) :=
  subMod64 (d.value b j i false) (d.weighted b j i) d.p
def Job.total (d : Job) (b : Plan) (j i : ℕ) :=
  Dot.addMod64 (d.weighted b j i) (d.value b j i false) d.p
def Job.pairRead (d : Job) (b : Plan) (j i : ℕ) :=
  Stride.access (d.readOnly b) (d.pairAt b (b.gap j)) i

def firstPos (b : Plan) (j i : ℕ) :=
  ofInt 32 ((twice i:ℤ) - remU 32 i (b.gap j))
def otherPos (b : Plan) (j i : ℕ) := (firstPos b j i + b.gap j)%2^32

theorem rem_eq (h : b.Valid) (hj : j < b.n.log2) (hi : i < b.n/2) :
    remU 32 i (b.gap j) = i%b.gap j :=
  remU_eq (hi.trans_le (Nat.div_le_self ..) |>.trans h.n32) (h.gap32 hj)

theorem first_eq (h : b.Valid) (hj : j < b.n.log2) (hi : i < b.n/2) :
    firstPos b j i = b.posAt j i false := by
  have := h.n32
  have := Nat.mod_le i (b.gap j)
  rw [firstPos,rem_eq h hj hi,twice_eq (by omega),← Int.ofNat_sub (by omega),
    asNat,Plan.posAt,Pairing.first,Nat.mod_eq_of_lt (by omega)]

theorem other_eq (h : b.Valid) (hj : j < b.n.log2) (hi : i < b.n/2) :
    otherPos b j i = b.posAt j i true := by
  rw [otherPos,first_eq h hj hi,Plan.posAt,← Pairing.next]
  exact Nat.mod_eq_of_lt (((h.split hj).inside hi true).trans h.n32)

def addrOf (b : Plan) (c : b.Index) (i : ℕ) :=
  (b.w*extend i%2^64+b.dst c)%2^64

theorem Setup.locate (u : Setup b d heap c) (hj : j < b.n.log2) (hi : i < b.n/2)
    {a : Bool} (e : k = b.posAt j i a) :
    addrOf b c k = b.pairPtr c j i a := by
  rw [e]
  exact u.addressRev ((u.valid.split hj).inside hi a)

def twOffset (b : Plan) (j i : ℕ) :=
  IntOp.wide ((b.n/b.gap j*(i%b.gap j))%2^32) 8

theorem twOffset_eq (h : b.Valid) (hj : j < b.n.log2) (i : ℕ) :
    twOffset b j i = (b.expAt j i <<< 3)%2^64 := by
  have lt : b.expAt j i < 2^32 := ((h.split hj).exponent_lt h.pos i).trans h.n32
  change IntOp.wide (b.expAt j i%2^32) 8 = _
  rw [Nat.mod_eq_of_lt lt,wide_eq lt (by decide),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem Setup.twiddles (u : Setup b d heap t.1) (hj : j < b.n.log2) (i : ℕ)
    (ok : ∀ l, d.readOnly b l → R l) :
    let e := (b.prog heap).env t
    let M := d.stageAt b heap j
    let k := b.expAt j i
    let a := b.table t.1
    Load e R M (.sp .global) 8 (IntOp.disp ((a+twOffset b j i)%2^64)) (d.roots k) ∧
    Load e R M (.sp .global) 8 (IntOp.disp ((a+8*b.n+twOffset b j i)%2^64)) (d.roots (b.n+k)) := by
  rw [twOffset_eq u.valid hj]
  exact u.roots (t:=t) ((u.valid.split hj).exponent_lt u.valid.pos i)
    (fun _ h => u.stays j _ (.inr h)) (fun _ h => ok _ (.inr h))

theorem Setup.pairStore (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (a : Bool) {x : ℕ}
    (eq : d.pair b.n b.inv (b.expAt j i) (d.value b j i false) (d.value b j i true) a = x) :
    Store ((b.prog heap).env t) (d.stageAt b heap (j+1)) .generic b.w
      (b.pairPtr t.1 j i a) x (d.output.cell b.w (b.posAt j i a)) := by
  refine u.write (t:=t) ((u.valid.split hj).inside hi a)
    (v:=d.stages b.w b.n b.inv (j+1)) (fun _ _ => d.stages_lt ..) ?_
  exact (d.pass_at b.w b.n b.inv (u.valid.split hj).pos (d.stages b.w b.n b.inv j) i a).trans
    (congrArg (· % 2^(8*b.w)) eq)

theorem Setup.weight_lt (u : Setup b d heap c) (j i : ℕ) :
    d.weighted b j i < 2^64 := by
  unfold Job.weighted
  split
  · exact times_lt ..
  · exact u.val64 ..


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
