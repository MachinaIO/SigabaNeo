import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTerm
import SigabaNeoStd.GPU.PTX.Block.Registers
import SigabaNeoStd.GPU.PTX.Block.Retain

/-! # Wiring the plane registers to each of the two shuffle trees -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)

set_option maxRecDepth 24576
set_option maxHeartbeats 3500000


def digits (r x : ℕ) : Bindings :=
  (List.range 11).map fun k => (r-k,Fixed.word x k)

def Mode.addresses (m : Mode) (a n i : ℕ) : Bindings :=
  m.atSite
    [(2,1835008),(6,1835008),(7,1835116),(8,1835148),(9,262152),(48,n)]
    [(4,a),(5,1835008),(6,1835116),(7,1835148),(8,1835180),(9,1835204),
     (10,1835228),(11,i),(13,262216),(33,1835072),(44,262152)]

def Mode.permanent (m : Mode) (a n i : ℕ) : Bindings :=
  (m.atSite 50 34,i)::(m.atSite 52 36,256)::
  (m.atSite 53 37,(low32 (u i &&& 31)).toNat)::
  (m.atSite 57 41,(low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632))).toNat)::
  (m.atSite 59 43,(low32 (1024 + shl32 (u i) 4)).toNat)::m.addresses a n i

def Mode.fields (m : Mode) (a n j x i : ℕ) : Bindings :=
  (m.atSite 71 45,j)::(digits (m.atSite 70 24) (if i = 0 then x else 0) ++
    m.permanent a n i)

def Mode.loop (m : Mode) (a n j x i : ℕ) :=
  point (m.atSite 72 57) (m.fields a n j x i)

def Mode.afterTree (m : Mode) (a n j x i : ℕ) (y : ℤ) :=
  point m.result.pc ((m.atSite 218 190,lo y)::(m.atSite 219 191,hi y)::
    (m.atSite [(216,i)] [] ++ m.fields a n j x i))

variable {i j a n : ℕ}

theorem accumulator_wire (r x i : ℕ) : unpackRegs (Pass.list (accumulator r x) i) =
    digits r (if i = 0 then x else 0) := by
  simp only [unpackRegs,Pass.list,accumulator,digits,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro k _
  have lt : Fixed.word x k < 2^64 := by unfold Fixed.word;omega
  by_cases h : i = 0
  · simp only [ite_eq_left h,toNat_ofNat_lt lt]
  · simp [h,Fixed.word]

theorem frame_wire (m : Mode) (ha : a < 2^64) (hn : n ≤ 11) (hj : j < 11)
    (x : ℕ) (hi : i < 256) :
    unpackRegs (Pass.list (m.frame a n j x) i) = m.fields a n j x i := by
  have d : unpackRegs (Pass.list (m.fixedFrame a n) i) = m.permanent a n i := by
    cases m <;>
      simp only [unpackRegs,Pass.list,Mode.fixedFrame,Mode.controls,Mode.atSite,
        List.cons_append,List.nil_append,List.map_cons,List.map_nil,Mode.permanent,Mode.addresses,
        toNat_ofNat_lt ha,toNat_ofNat_lt (show n < 2^64 by omega),
        toNat_ofNat_lt (show i < 2^64 by omega)] <;> rfl
  have accumulator_wire_aux := accumulator_wire (m.atSite 70 24) x i
  simp only [Mode.frame,Mode.fields,Pass.list,unpackRegs,List.map_cons,List.map_append] at *
  rw [d,accumulator_wire_aux,toNat_ofNat_lt (by omega : j < 2^64)]

theorem partial_wire (m : Mode) (ha : a < 2^64) (hn : n ≤ 11) (hj : j < 11)
    (x : ℕ) (hi : i < 256) (y : ℤ) :
    unpackRegs (liveAt m.partials y (m.frame a n j x) i) =
      (m.atSite 73 47,lo y)::(m.atSite 75 49,Sum.hi y)::m.fields a n j x i := by
  rw [← frame_wire m ha hn hj x hi]
  cases m <;> simp only [Mode.partials,Mode.atSite,pair,liveAt,unpackRegs,List.map_cons,word_lo,word_hi]

theorem result_wire {z : Thread} {m : Mode} {x : ℕ} {y : ℤ}
    (ha : a < 2^64) (hn : n ≤ 11) (hj : j < 11) (hi : i < 256)
    (h : Abs z m.result.pc (liveAt m.result y (m.finalFrame a n j x) i)) :
    Scalar.Live z (m.afterTree a n j x i y) := by
  rw [← wire] at h
  rw [Mode.afterTree,← frame_wire m ha hn hj x hi]
  cases m <;> simp only [Mode.result,Mode.finalFrame,Mode.atSite,pair,liveAt,unpackRegs,
    List.cons_append,List.nil_append,List.map_cons,Pass.list,word_lo,word_hi,
    toNat_ofNat_lt (show i < 2^64 by omega)] at * <;> exact h


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
