import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotInner

/-!
# The memory handed from the dot launch to the refill launch

The refill launch may run on a different heap with fresh arguments. It
only has to find, byte for byte, the `11*4*w` signed partials written by the
dot launch, the saved coin, accumulator and tail, the proposal status and
the Gram row bound. The dot launch itself leaves the last four alone.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

open DecisionFirst (Request Workspace)
open WorkLayout (pitch coinIndex sumIndex drawStatus)

set_option maxRecDepth 8192

variable {base w : ℕ} {key draw work q : Buffer} {k n i x : ℕ} {heap : List Alloc} {a : Request}
    {out fresh : Mem} {sum tail : ℕ} {l : Loc}

/-- The bytes of the refill input that are copied from the memory left by
the dot launch: `88*w` words of partials, three coin words, the eleven
accumulator words with the eight tail words, the status and the row bound. -/
structure Carries (base w : ℕ) (key draw work : Buffer) (out fresh : Mem) : Prop where
  columns : ∀ i < 88*w, ∀ l, work.field 8 (2*pitch base w+i) l → fresh l = out l
  coins : ∀ i < 3, ∀ l, work.field 8 (coinIndex base w+i) l → fresh l = out l
  words : ∀ i < 19, ∀ l, work.field 4 (sumIndex base w+i) l → fresh l = out l
  status : ∀ l, draw.field 4 (drawStatus w) l → fresh l = out l
  row : ∀ l, key.field 8 (Norm.rowIndex w) l → fresh l = out l

theorem moved (same : ∀ l, q.field n i l → fresh l = out l) (h : q.initialized out n i x) :
    q.initialized fresh n i x :=
  ⟨h.1,fun j hj => (same _ ⟨j,hj,rfl⟩).trans (h.2 j hj)⟩

theorem Carries.partial (c : Carries base w key draw work out fresh) {j : ℕ} {v : ℤ}
    (hj : j < 44*w) (h : available work out (pitch base w+j) v) :
    available work fresh (pitch base w+j) v := by
  obtain ⟨lo,hi⟩ := h
  have pl : 2*(pitch base w+j) = 2*pitch base w+2*j := by omega
  have ph : 2*(pitch base w+j)+1 = 2*pitch base w+(2*j+1) := by omega
  unfold available
  rw [pl] at lo
  rw [ph] at hi
  rw [ph,pl]
  exact ⟨moved (c.columns _ (by omega)) lo,moved (c.columns _ (by omega)) hi⟩

/-- The control words and the resumable workspace in a given memory. -/
structure Resume (base w : ℕ) (key draw work : Buffer) (m : Mem) (sum tail : ℕ) (a : Request) :
    Prop where
  current : draw.initialized m 4 (drawStatus w) a.status
  bound : key.initialized m 8 (Norm.rowIndex w) a.row
  previous : Workspace base w work m sum tail a

theorem Resume.carry (s : Resume base w key draw work out sum tail a)
    (c : Carries base w key draw work out fresh) : Resume base w key draw work fresh sum tail a :=
  ⟨moved c.status s.current,moved c.row s.bound,
    fun i hi => moved (c.coins i hi) (s.previous.coins i hi),
    fun i hi => moved (c.words i (by omega)) (s.previous.sum i hi),
    fun i hi => moved (by rw [Nat.add_assoc]; exact c.words (11+i) (by omega))
      (s.previous.bound i hi)⟩

/-- A field away from the two-word partials is not written by any
block of the dot launch. -/
theorem Dot.outside (hl : q.field n i l)
    (far : q.slot = work.slot → q.offset+n*i+n ≤ work.offset+16*WorkLayout.pitch base w ∨
      work.offset+16*(WorkLayout.pitch base w+44*w) ≤ q.offset+n*i) : ¬∃ c, Dot.writes base w work c l := by
  obtain ⟨j,hj,rfl⟩ := hl
  rintro ⟨c,(⟨_,_,e⟩|e)|e⟩
  · exact e
  · exact no_heap e rfl
  · have lt : c.1.val < 44*w := by have := c.1.isLt; omega
    rcases e with ⟨m,hm,eq⟩|⟨m,hm,eq⟩ <;>
      obtain ⟨slot,pos⟩ := Loc.heap.inj eq <;> have := far slot <;> omega

theorem Dot.keep {f : Dot.Data} {z : State (Dot.Id w)}
    (go : Output (Dot.machine base w draw work heap) (Dot.writes base w work) (Dot.memory base w work f) z)
    (h : q.initialized (Dot.machine base w draw work heap).init n i x)
    (far : q.slot = work.slot → q.offset+n*i+n ≤ work.offset+16*WorkLayout.pitch base w ∨
      work.offset+16*(WorkLayout.pitch base w+44*w) ≤ q.offset+n*i) : q.initialized z.mem n i x := by
  refine ⟨h.1,fun j hj => ?_⟩
  rw [go.preserved _ (Dot.outside ⟨j,hj,rfl⟩ far)]
  exact h.2 j hj

/-- The dot launch preserves everything the refill reads besides the partials. -/
theorem Resume.afterDot {f : Dot.Data} {z : State (Dot.Id w)}
    (s : Resume base w key draw work (Dot.machine base w draw work heap).init sum tail a)
    (go : Output (Dot.machine base w draw work heap) (Dot.writes base w work)
      (Dot.memory base w work f) z)
    (apart : draw.slot ≠ work.slot) (distinct : key.slot ≠ work.slot) :
    Resume base w key draw work z.mem sum tail a := by
  refine ⟨Dot.keep go s.current fun e => (apart e).elim,
    Dot.keep go s.bound fun e => (distinct e).elim,
    fun i hi => Dot.keep go (s.previous.coins i hi) fun _ => .inr ?_,
    fun i hi => Dot.keep go (s.previous.sum i hi) fun _ => .inr ?_,
    fun i hi => Dot.keep go (s.previous.bound i hi) fun _ => .inr ?_⟩ <;>
  simp only [coinIndex,sumIndex] <;> omega

/-- Legality of the refill launch. No field mentions a computed value. -/
structure Launch (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc) : Prop where
  width : w ≤ 60
  tiles : 0 < w
  admit : (launch base w key draw work k heap).Admits (kernel base w)
  secret : key.Fits heap (4*KeyLayout.flagIndex w+4)
  proposal : draw.Fits heap (4*drawStatus w+4)
  target : work.Fits heap (4*(sumIndex base w+19)+4)
  separate : draw.slot ≠ work.slot
  round : 1 ≤ k ∧ k ≤ 224

/-- The raw refill input from a legal launch, the saved words and the
partials found in its initial memory. -/
theorem Launch.input (go : Launch base w key draw work k heap) {parts : ℕ → ℕ → ℤ}
    (s : Resume base w key draw work (machine base w key draw work k heap).init sum tail a)
    (arrived : ∀ j < 11, ∀ i < 4*w,
      available work (machine base w key draw work k heap).init (pitch base w+(4*w*j+i))
        (parts j i))
    (pad : ∀ j i, 4*w ≤ i → parts j i = 0) (small : ∀ j i, |parts j i| ≤ 2^108)
    (radius : a.row ≤ 2^35) (acc : sum < 2^352) (limit : tail < 2^256) :
    Input base w key draw work k heap ⟨sum,tail,parts⟩ a :=
  ⟨go.width,go.tiles,go.admit,go.secret,go.proposal,go.target,go.separate,go.round,radius,
    s.current,s.bound,s.previous,arrived,pad,small,acc,limit⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
