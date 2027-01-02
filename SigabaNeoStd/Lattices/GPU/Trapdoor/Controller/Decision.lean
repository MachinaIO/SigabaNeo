import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Decision

/-! # First comparison and subsequent refinements on the saved uniform variate -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

open Compiled.Sum.Decide

def decision (s : Shape) (u : Buffers) (m : Mode) (r : ℕ) : Plan :=
  ⟨m,s,u.addresses .sample,r⟩

def inputs (p : Plan) (B : Bank) : Data :=
  ⟨Bank.word B 7 p.s.keyStatus 4,Bank.word B 3 p.s.drawStatus 4,Bank.word B 7 p.s.bound 8,
    fun j i => pair B (Sum.location p.s (p.s.tiles*j+i)),Bank.array B p.coinSlot p.coinStart 8,
    natural B p.baseSum 11,natural B p.baseTail 8⟩

def compare (s : Shape) (u : Buffers) (m : Mode) (r : ℕ) (B : Bank) :=
  let p := decision s u m r
  u.save (p.image (inputs p B) (Bank.memory B))

theorem layout (h : Setup s .sample u) (m : Mode) (r : ℕ) (B : Bank) :
    (decision s u m r).Layout (u.heap B) := by
  have align : s.comparison%8 = 0 := by unfold Shape.comparison Shape.partialSum; omega
  have off := draw_align s
  have saved : Region (u.heap B) 3 (s.drawBytes+s.comparison) 8 3
      (u.base 3+s.drawBytes+s.comparison) := by
    refine h.region (by decide) (Nat.add_assoc ..) (by omega) (by decide) ?_
    change s.drawBytes+s.comparison+8*3 ≤ s.drawBytes+(s.comparison+104)
    omega
  have bound : s.bound%8 = 0 := by unfold Shape.bound; rw [row_eq]; omega
  refine ⟨h.keyRegion (b:=s.bound) bound (by decide) (by unfold Shape.keyBytes; omega),
    h.keyRegion (b:=s.keyStatus) (by unfold Shape.keyStatus; omega) (by decide)
      (by unfold Shape.keyBytes Shape.keyStatus; omega),
    draw_status h,partials h,?_,saved,?_,?_⟩
  · cases m with
    | refill => exact saved
    | first =>
      change Region (u.heap B) 4 (8*s.whiteWords) 8 3 (u.base 4+8*s.whiteWords)
      refine h.region (by decide) rfl (by omega) (by decide) ?_
      exact le_trans (by unfold Shape.perturbWords; omega : 8*s.whiteWords+8*3 ≤ 8*s.perturbWords)
        (Nat.mul_le_mul_left 8 (le_max_left ..))
  · change Region (u.heap B) 3 (s.drawBytes+s.sum) 4 11 (u.base 3+s.drawBytes+s.sum)
    refine h.region (by decide) (Nat.add_assoc ..) (by unfold Shape.sum; omega) (by decide) ?_
    change s.drawBytes+(s.comparison+24)+4*11 ≤ s.drawBytes+(s.comparison+104)
    omega
  · change Region (u.heap B) 3 (s.drawBytes+s.tailBound) 4 8 (u.base 3+s.drawBytes+s.tailBound)
    refine h.region (by decide) (Nat.add_assoc ..) (by unfold Shape.tailBound; omega) (by decide) ?_
    change s.drawBytes+(s.comparison+68)+4*8 ≤ s.drawBytes+(s.comparison+104)
    omega

theorem input_at {M : Mem} (h : u.Initial B M) (p : Plan) : p.Input M (inputs p B) := by
  have slot : p.coinSlot < 9 := by unfold Plan.coinSlot; cases p.mode <;> decide
  exact ⟨fun _ => h.word (k:=7) (by decide) _ _,h.word (k:=3) (by decide) _ _,
    h.word (k:=7) (by decide) _ _,fun _ _ _ _ => read_pair h _,
    h.array slot _ _ _,fun _ => read_natural h _ _,fun _ => read_natural h _ _,
    fun _ => natural_lt B p.baseTail 8⟩

theorem copy_decision {M N : Mem} (h : Copies M N) (p : Plan) (d : Data) :
    Copies (p.image d M) (p.image d N) := by
  have memo : Copies (p.remember d M) (p.remember d N) := by
    unfold Plan.remember
    split
    · exact h.paint
    · exact h
  unfold Plan.image
  split
  · exact h.put
  unfold Plan.selected
  split
  · unfold Plan.endImage
    split
    · unfold Plan.save Plan.flag
      exact memo.paint.paint.put
    · exact h.put
  · exact h

theorem compare_run (h : Setup s .sample u) {m : Mode} {r : ℕ}
    (v : (decision s u m r).Valid)
    (fit : (decision s u m r).descriptor.Fits SampleOp.sizes) (B : Bank) :
    Step u SampleOp.artifact (decision s u m r).descriptor B (compare s u m r B) := by
  let p := decision s u m r
  let P := p.prog (u.heap B)
  have ready : Ready SampleOp.artifact (fun _ => p.mode.kernel) p.descriptor (u.heap B) := by
    have eq : SampleOp.decoded p.descriptor.op = p.mode.kernel := by cases m <;> rfl
    obtain ⟨dec,g,b,a,c⟩ := SampleOp.ready fit (h.valid.placed B)
    exact ⟨dec.trans (congrArg some eq),g,b,eq ▸ a,eq ▸ c⟩
  have start : u.Initial B P.init := Buffers.initial (ℓ:=p.call (u.heap B)) rfl _
  have link : p.Link (u.heap B) (inputs p B) :=
    ⟨v,h.valid.placed B,layout h m r B,ready.admitted,input_at start p⟩
  obtain ⟨M,eq,run⟩ := link.run (n:=1) (by decide)
  exact Step.of_total ready run ((copy_decision start.copies p (inputs p B)).left eq)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
