import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixReduce

/-! # A product and its carry through the two accumulator words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform DoubleWord

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

variable {s w n a : ℕ}

namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes) (j s w n a : ℕ)

def multiplied := point 402 ((309,a%base)::(308,a/base)::regs b d t j s w n)
def direct := point 495 ((309,a%base)::(308,a/base)::regs b d t j s w n)
def increment := point 590 (regs b d t j s w n)
def added := point 415 ((64,w%base)::(65,w/base)::(269,n)::retained b d t j s)

end Frame

def Job.term (d : Job) (i j : ℕ) := (d.x i j).value * (d.y i j).value

theorem Setup.term_lt (u : Setup b d heap c) (hi : i < b.extent c) (hj : j < b.inner) :
    d.term i j < base*base := prod_lt (u.x64 hi hj) (u.y64 hi hj)

theorem multiply (u : Setup b d heap t.1) (hi : xLane t.2 < b.extent t.1) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.run b d t j s w n) P.init
      (Frame.multiplied b d t j s w n (d.term (xLane t.2) j)) := by
  refine (factors u hi hj).chain ?_
  have eq := (mul_eq (u.y64 hi hj) (u.x64 hi hj)).trans (congrArg limbs (Nat.mul_comm ..))
  refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 2 [] .stop) rfl ?_
  exact path%[2,rfl,rfl,congrArg some (congrArg Prod.fst eq),congrArg some (congrArg Prod.snd eq),
    kept% 32]

theorem direct (u : Setup b d heap t.1) (unbatched : Dot.batch d.p = 0) (ha : a < base*base)
    (hs : s < base) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.multiplied b d t j s w n a) P.init
      (Frame.increment b d t j (Dot.addMod64 s (Barrett.reduce a d.p) d.p) w n) := by
  have cfg := u.first (t:=t)
  have g := (Power.stop_eq (batch_lt d.p)).trans (decide_eq_true unbatched)
  let mu := limbs (Barrett.reciprocal d.p)
  have e := (Reciprocal.reduce_eq ha u.layout.pos u.bound).trans (Barrett.reduce_eq u.layout.pos ha).symm
  refine Through.chain (N:=(b.prog heap).init) (z:=Frame.direct b d t j s w n a) ?_ ?_
  · refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 1 [] (.branch true .stop)) rfl ?_
    exact path%[1,congrArg some g,rfl,rfl,kept% 34]
  · have eq := (Ntt.sum64_eq hs (Reciprocal.reduce (limbs a) mu d.p) u.bound).trans
      (congrArg (fun v => Dot.addMod64 s v d.p) e)
    refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 80 [.load mu.2,.load mu.1] (.branch true .stop)) rfl ?_
    exact path%[useParam cfg.hi Job.allow (u.recip 8 (by decide)),2,
      useParam cfg.lo Job.allow (u.recip 0 (by decide)),76,rfl,rfl,rfl,rfl,rfl,
      congrArg some eq,kept% 29]

theorem addWide (batched : Dot.batch d.p ≠ 0)
    (ha : a < base*base) (hw : w < base*base) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.multiplied b d t j s w n a) P.init
      (Frame.added b d t j s ((w+a)%2^128) n) := by
  have g := (Power.stop_eq (batch_lt d.p)).trans (decide_eq_false batched)
  have eq := (DoubleWord.sum_eq ha hw).trans (congrArg limbs
    (congrArg (· % (base*base)) (Nat.add_comm a w)))
  refine through (C:=raw_matrix_mul_kernel.body)
    (path:=.block 1 [] (.branch false (.block 11 [] .stop))) rfl ?_
  exact path%[1,congrArg some g,11,rfl,rfl,congrArg some (congrArg Prod.fst eq),
    congrArg some (congrArg Prod.snd eq),kept% 30]

theorem checkCount (hn : n < Dot.batch d.p) :
    let v := Dot.batch d.p
    taken (bit (Cmp.ne.on 64 true ((n+1)%base) v)) = decide (n+1 ≠ v) := by
  have lim := batch_lt d.p
  dsimp only
  rw [Nat.mod_eq_of_lt (show n+1 < base from lt_of_le_of_lt hn lim),taken_bit]
  change (!(Cmp.eq.on 64 true (n+1) (Dot.batch d.p))) = _
  rw [decide_not]
  exact congrArg Bool.not (by rw [Bool.eq_iff_iff,signed64 (show n+1 < base from lt_of_le_of_lt hn lim) lim,decide_eq_true_eq])

theorem continueBatch (hn : n < Dot.batch d.p) (more : n+1 ≠ Dot.batch d.p) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.added b d t j s w n) P.init
      (Frame.increment b d t j s w (n+1)) := by
  have eq := Nat.mod_eq_of_lt (show n+1 < base from lt_of_le_of_lt hn (batch_lt d.p))
  refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
  exact path%[2,congrArg some ((checkCount hn).trans (decide_eq_true more)),rfl,rfl,
    rfl,congrArg some eq,kept% 30]

theorem reduceBatch (u : Setup b d heap t.1) (hw : w < base*base)
    (hn : n < Dot.batch d.p) (full : n+1 = Dot.batch d.p) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.added b d t j s w n) P.init
      (Frame.increment b d t j s (Dot.wideMod w d.p) 0) := by
  have lt := (Nat.mod_lt w u.layout.pos).trans u.bound
  rw [Dot.wideMod_eq u.layout.pos hw]
  refine Through.chain ?_ ((reduction (j:=j) (s:=s) u hw).chain ?_)
  · refine through (C:=raw_matrix_mul_kernel.body)
      (path:=.block 2 [] (.branch false .stop)) rfl ?_
    exact path%[2,congrArg some ((checkCount hn).trans (decide_eq_false (not_not.mpr full))),
      rfl,rfl,kept% 31]
  · refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 2 [] .stop) rfl ?_
    exact path%[2,rfl,rfl,rfl,rfl,rfl,congrArg some (Nat.mod_eq_of_lt lt).symm,
      congrArg some (Nat.div_eq_of_lt lt).symm,kept% 27]

theorem increment (h : b.Valid) (hj : j < b.inner) :
    let P := b.prog heap
    Through P t (d.input b t.1) blank P.init (Frame.increment b d t j s w n) P.init
      (Frame.test b d t (j+4) s w n) := by
  have hi := h.leftDims.2
  have lt : j+4 < 2^64 := by omega
  have eq := Nat.mod_eq_of_lt lt
  have g : taken (ltU 64 ((j+4)%2^64) b.inner) = decide (j+4 < b.inner) := by
    rw [eq,lt_branch lt (within64 hi)]
  rw [Frame.test]
  split
  · rename_i yes
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
    exact path%[2,congrArg some (g.trans (decide_eq_true yes)),rfl,rfl,congrArg some eq,kept% 31]
  · rename_i no
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 2 [] (.branch false .stop)) rfl ?_
    exact path%[2,congrArg some (g.trans (decide_eq_false no)),rfl,rfl,kept% 14]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
