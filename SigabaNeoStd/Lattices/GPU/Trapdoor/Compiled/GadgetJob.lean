import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSpace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOctetExit

/-!
# Launch conditions and per-coefficient memory for gadget sampling
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)
open Octet (region)

/-- Inputs of the online sampler. The perturbation is indexed as an
unsigned word in the original proposal, before adding the signed digit. -/
structure Values where
  target : ℕ → ℕ
  ap : ℕ → ℕ
  status : ℕ
  noise : ℕ → ℕ

/-- Assumptions on the buffers read and written by the launch. -/
structure Setup (p : Params) (f : Tape) (a : Values) : Prop where
  input : Entry.Input p a.target a.status a.ap
  tape : Read.Tape p f
  separate : Space.Separate p
  residues : a.status = 0 → ∀ k < Entry.degree, a.ap k < Entry.modulus
  noise : ∀ j < p.width, ∀ k < Entry.degree,
    p.draw.initialized (machine p).init 8 (Entry.rows+k+1024*j) (a.noise (Entry.rows+k+1024*j))
  work : p.work.Fits p.heap (Post.span p)
  out : p.out.Fits p.heap (Status.outBytes p.width)
  work_addr : p.work.addr < 2^64

variable {p : Params} {k : ℕ} {t : Id p} {M N : Mem} {f : Tape} {a : Values}

theorem Setup.draw (h : Setup p f a) : p.draw.Fits p.heap (Row.span p.width) := by
  obtain ⟨align,d,b,c,e⟩ := h.input.draw
  exact ⟨align,d,b,c,le_trans (Nat.add_le_add_left (show Row.span p.width ≤
    Entry.proposalBytes p.width by unfold Row.span Entry.rows Entry.proposalBytes WorkLayout.drawStatus WorkLayout.imageIndex; omega) _) e⟩

theorem Setup.rows (h : Setup p f a) : p.out.Fits p.heap (Row.span p.width) := by
  obtain ⟨align,d,b,c,e⟩ := h.out
  exact ⟨align,d,b,c,le_trans (Nat.add_le_add_left (show Row.span p.width ≤
    Status.outBytes p.width by unfold Row.span Entry.rows Status.outBytes WorkLayout.ap; omega) _) e⟩

/-- A single active coefficient with the expected output image and the
global status bound of its launch. -/
structure Job (p : Params) (k : ℕ) where
  inside : k < 8*p.blocks
  active : k < Entry.degree
  separate : Space.Separate p
  image : Mem
  cap : ℕ
  result : Id p → ℕ

theorem Job.act (j : Job p k) (h : coeff t = k) : Entry.Active t :=
  h.trans_lt j.active

def Job.goal (j : Job p k) : Octet.Goal p k where
  active := j.inside
  read := Space.read
  own := Space.own
  free := fun _ _ ht hu => j.separate.free (j.act ht) (j.act hu)
  sep := fun _ ht => j.separate.sep (j.act ht)
  apart := fun _ ht => j.separate.apart (j.act ht)
  output := region (p := p) k Space.published
  image := j.image
  cap := j.cap
  result := j.result

/-- All the read-only data still have their initial values. -/
def Inputs (p : Params) (M : Mem) := ∀ l, Space.common p l → (machine p).init l = M l

theorem Inputs.coins (h : Inputs p M) (i : ℕ) (l : Loc) (a : p.coins.field 8 i l) :
    (machine p).init l = M l := h _ (.inr (.inl ⟨i,a⟩))

theorem Inputs.change (h : Inputs p M) {j : Job p k} {B : Id p → WriteSet}
    (e : Octet.Change j.goal M N B) : Inputs p N := by
  intro l r
  exact (h _ r).trans (e.kept _ fun ⟨t,ht,w⟩ =>
    j.separate.disjoint (t := t) l (e.owned t ht l w) r)

/-- Equalities preserved during a scalar draw. Only the private frame of
the winning lane may change on a tied round. -/
def Preserves (M N : Mem) := ∀ l, ¬Scalar.Depot.Private l → M l = N l

theorem Preserves.refl (M : Mem) : Preserves M M := fun _ _ => rfl

theorem Preserves.trans {K : Mem} (h : Preserves M K) (g : Preserves K N) :
    Preserves M N := fun l n => (h l n).trans (g l n)

theorem Preserves.field (h : Preserves M N) {b : Buffer} {w i v : ℕ}
    (m : b.initialized M w i v) : b.initialized N w i v := by
  refine ⟨m.1,fun j hj => ?_⟩
  exact (h _ (by rintro ⟨_,_,_,_,e⟩; cases e)).symm.trans (m.2 j hj)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
