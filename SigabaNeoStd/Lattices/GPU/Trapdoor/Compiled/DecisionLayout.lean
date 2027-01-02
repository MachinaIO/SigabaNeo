import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCascade
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Depot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DrawAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramAddress
import SigabaNeoStd.GPU.PTX.Block.Predicates

/-! # Native arguments and memory regions of the two decision entries -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 32768
set_option maxHeartbeats 5800000


def Mode.kernel (m : Mode) := m.atSite decision_first_kernel decision_refill_kernel
def Mode.frameSpace (m : Mode) : Depot.Frame :=
  ⟨m.atSite "__local_depot17" "__local_depot18",1835008,m.atSite 43 61⟩
def Mode.expected (m : Mode) := m.atSite 0 5
def Mode.number (m : Mode) (s : Shape) := m.atSite (2*s.components-1) 11

theorem Mode.regular (m : Mode) : Ordinary m.kernel := by
  cases m <;> exact ⟨fun _ => rfl,rfl,rfl⟩

theorem Mode.locate (m : Mode) (dyn c t : ℕ) (al i : ℕ) (hi : i < 4*m.frameSpace.words)
    (ha : 4%al = 0) (hu : i%al = 0) :
    (m.kernel.vars dyn).locate c t .local al (m.frameSpace.base+i) =
      some (.byte m.frameSpace.name (some (c,some t)) i) := by
  have vs : (m.kernel.vars dyn).vars.filter (·.space == .local) =
      [⟨m.frameSpace.name,.local,m.frameSpace.base,4*m.frameSpace.words,4,[]⟩] := by cases m <;> rfl
  simp [Vars.locate,vs,ha,hu,hi]

structure Plan where
  mode : Mode
  s : Shape
  addr : Addresses
  round : ℕ

structure Data where
  keyFlag : ℕ
  drawFlag : ℕ
  bound : ℕ
  parts : ℕ → ℕ → ℤ
  comparison : ℕ → ℕ
  sum : ℕ
  tail : ℕ

namespace Plan

variable (p : Plan)

def work := p.addr.work p.s
def coin := p.mode.atSite (p.addr.coins+8*p.s.whiteWords) (p.work+p.s.comparison)
def coinSlot := p.mode.atSite 4 3
def coinStart := p.mode.atSite (8*p.s.whiteWords) (p.s.drawBytes+p.s.comparison)
def count := p.mode.number p.s
def context : Context := ⟨p.mode,p.work,p.count,p.s.scale⟩
def seed (d : Data) := p.mode.atSite 0 d.sum
def total (d : Data) := p.context.total p.s d.parts (p.seed d) p.count
def shared (d : Data) (M : Mem) := snapshot p.s d.parts (p.count-1) M

def descriptor : Launch SampleOp := Launch.grid1 (p.mode.atSite .first .refill) 1
  [p.s.packed,p.addr.key,p.addr.draw,p.work,p.coin,p.round]

abbrev call (heap : List Alloc) := p.descriptor.native heap
abbrev prog (heap : List Alloc) : Machine Id := (p.call heap).prog p.mode.kernel

structure Valid : Prop where
  shape : p.s.Valid
  first : p.mode = .first → p.round = 0
  positive : p.mode = .refill → 0 < p.round
  round : p.round ≤ p.s.sampling.refinements

structure Layout (heap : List Alloc) : Prop where
  bound : Region heap 7 p.s.bound 8 1 (p.addr.key+p.s.bound)
  keyFlag : Region heap 7 p.s.keyStatus 4 1 (p.addr.key+p.s.keyStatus)
  drawFlag : Region heap 3 p.s.drawStatus 4 1 (p.addr.draw+p.s.drawStatus)
  buf : Buffer p.s p.work heap
  coin : Region heap p.coinSlot p.coinStart 8 3 p.coin
  saved : Region heap 3 (p.s.drawBytes+p.s.comparison) 8 3 (p.work+p.s.comparison)
  sum : Region heap 3 (p.s.drawBytes+p.s.sum) 4 11 (p.work+p.s.sum)
  tail : Region heap 3 (p.s.drawBytes+p.s.tailBound) 4 8 (p.work+p.s.tailBound)

structure Input (M : Mem) (d : Data) : Prop where
  keyFlag : p.mode = .first → Word.At M 7 p.s.keyStatus 4 d.keyFlag
  drawFlag : Word.At M 3 p.s.drawStatus 4 d.drawFlag
  bound : Word.At M 7 p.s.bound 8 d.bound
  parts : ∀ j < p.count, ∀ i < p.s.tiles,
    signedPair M 3 (location p.s (p.s.tiles*j+i)) (d.parts j i)
  coins : ArrayAt M p.coinSlot p.coinStart 8 3 d.comparison
  sum : p.mode = .refill → ArrayAt M 3 (p.s.drawBytes+p.s.sum) 4 11 (Fixed.word d.sum)
  tail : p.mode = .refill → ArrayAt M 3 (p.s.drawBytes+p.s.tailBound) 4 8 (Fixed.word d.tail)
  tailFits : p.mode = .refill → d.tail < 2^256

theorem device (heap : List Alloc) : Device (p.prog heap) p.mode.code := by
  have table : (p.mode.kernel.vars 0).vars.filter (·.space == .shared) = [array] := by
    cases p.mode <;> rfl
  rw [show p.mode.code = p.mode.kernel.body by cases p.mode <;> rfl]
  exact Sum.device (op:=p.mode.atSite SampleOp.first .refill) (x:=1) (y:=1)
    (args:=[p.s.packed,p.addr.key,p.addr.draw,p.work,p.coin,p.round]) (heap:=heap) table

theorem localMemory (heap : List Alloc) (t : Id) :
    p.mode.frameSpace.In ((p.prog heap).env t) t :=
  ⟨by cases p.mode <;> decide,
    p.mode.locate 0 t.1 t.2⟩

theorem count_pos : 0 < p.count := by
  have := p.s.components_range
  unfold count Mode.number
  cases p.mode <;> simp only [Mode.atSite] <;> omega

theorem limit : p.count ≤ p.mode.atSite 3 11 := by
  have := p.s.components_range
  unfold count Mode.number
  cases p.mode <;> simp only [Mode.atSite] <;> omega

theorem count_le : p.count ≤ 11 :=
  p.limit.trans (by cases p.mode <;> decide)

theorem count_refill (h : p.mode = .refill) : p.count = 11 := by rw [count,h]; rfl

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
