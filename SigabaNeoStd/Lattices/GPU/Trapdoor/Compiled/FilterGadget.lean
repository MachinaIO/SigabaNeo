import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Filter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CandidateRun

/-! # Three-limb Gaussian distance at a positional sampling stage -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float Candidate

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000


variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {d k a b : ℕ} {o : Candidate.Offer}

def distanceRegs (d k a b : ℕ) (o : Candidate.Offer) :=
  point 702 [(547,d%2^128%2^64),(551,d%2^128/2^64),(563,d/2^128),
    (493,(denominator a b).1),(483,(denominator a b).2),(263,cvt 64 (2^k)),
    (519,o.b),(520,o.value),(518,o.top.val)]

theorem normalizeGadget (u : At .gadget P t) (hk : k < 64) (hd : d < 2^192)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) :
    let endpoints := PTX.gadget d a b k
    Preserves P t 591 blank blank M N (distanceRegs d k a b o)
      (Site.gadget.start endpoints.1 endpoints.2 o.b o.value o.top) := by
  have ht : d / 2^128 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hd
  have pair : d % 2^128 < 2^128 := Nat.mod_lt _ (by decide)
  have hm : d % 2^128 / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr pair
  have hl : d % 2^128 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have f := splitWord_eq pair
  have n := tripleWord_eq hd
  obtain ⟨l,h,p,q⟩ := scaled hk n (Span.triple hd)
  have result := PTX.gadget_eq hd ha hb hk
  refine protectedPath (path:=.read (.block 20 [] .stop) .stop) u (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,⟨rfl,downCast ht⟩,⟨rfl,(with128 ht).1⟩,
    ⟨rfl,downCast hm⟩,⟨rfl,(with64 hm).1⟩,⟨rfl,downCast hl⟩,
    ⟨rfl,alu_defined f.1⟩,⟨rfl,alu_defined n.1⟩,⟨rfl,l.defined⟩,
    ⟨rfl,upCast ht⟩,⟨rfl,(with128 ht).2⟩,
    ⟨rfl,upCast hm⟩,⟨rfl,(with64 hm).2⟩,⟨rfl,upCast hl⟩,
    ⟨rfl,alu_defined f.2⟩,⟨rfl,alu_defined n.2⟩,⟨rfl,h.defined⟩,
    ⟨rfl,p.defined⟩,⟨rfl,alu_defined result.1⟩,⟨rfl,q.defined⟩,⟨rfl,alu_defined result.2⟩,
    rfl,rfl,kept% 5]

def positional (d k a b : ℕ) (o : Candidate.Offer) :=
  let bounds := PTX.gadget d a b k
  PTX.test bounds.1 bounds.2 o.b o.top

theorem previewGadget (u : At .gadget P t) (hk : k < 64) (hd : d < 2^192)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) (ob : o.b ≤ 16) :
    Preserves P t 591 blank blank M N (distanceRegs d k a b o)
      (Site.gadget.result o.b o.value o.top (positional d k a b o)) :=
  (normalizeGadget u hk hd ha hb).before
    ((run u ob (gadgetEnds hk hd ha hb)).smaller (by decide))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
