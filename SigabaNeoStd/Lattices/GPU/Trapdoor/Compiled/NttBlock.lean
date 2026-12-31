import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSetup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDrain

/-!
# One complete block, including in-place transforms
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

noncomputable section

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc}
  {b : Ports} {f : Bool} {tab : Table p} {c : Group rows count}
  {x y : ℕ → ZMod p} {M N : Mem}

def middle (tab : Table p) (f : Bool) (x : ℕ → ZMod p) :=
  iterations tab f (firstValues tab f x)

def result (tab : Table p) (f : Bool) (x : ℕ → ZMod p) :=
  lastValues tab f (middle tab f x)

def inputs (b : Ports) (f : Bool) (d j : ℕ) (l : Loc) := source b f j l ∨ shared d l

def writes (b : Ports) (d j : ℕ) (l : Loc) := shared d l ∨ rowBytes b.dst j l

omit [Fact p.Prime] in
theorem image_fixed {l : Loc} {d : ℕ} (h : fixedInputs b f l) :
    M l = image tab f d y M l := by
  rcases h with h | ⟨_,_,h|h⟩ | ⟨_,h|h⟩
  · cases l with
    | byte _ w _ => cases w <;> first | rfl | exact h.elim
    | _ => exact h.elim
  all_goals
    obtain ⟨_,_,rfl⟩ := h
    rfl

omit [Fact p.Prime] in
theorem image_row {v : Buffer} {d j : ℕ} (h : rowWords v j N x) :
    rowWords v j (image tab f d y N) x :=
  fun i hi => ⟨(h i hi).1,fun k hk => (h i hi).2 k hk⟩

omit [Fact p.Prime] in
theorem Resident.agree {d : ℕ} (h : Resident tab f d x M) (k : Resident tab f d x N) :
    ∀ l, shared d l → M l = N l := by
  intro l hl
  by_cases ha : bank d l
  · obtain ⟨i,hi,w⟩ := ha
    exact (h.data i hi).agree (k.data i hi) w
  exact h.unchanged k l hl ha

/-- The first barrier makes the entire shared tile available. Each later
pass overwrites only the coefficients. Its last barrier precedes every
global store, including stores that alias the original input row. -/
theorem transform_block (h : Input packed heap f c b tab x)
    (free : ∀ l, rowBytes b.dst (poly c) l → ¬fixedInputs b f l)
    (out : rowWords b.dst (poly c) N (result tab f x)) :
    let P := machine rows count packed heap f
    ∃ z, Block.Spec P (blockOf c) 2 (inputs b f c (poly c)) (writes b c (poly c))
        (initial P) z ∧ stopped P c z ∧ rowWords b.dst (poly c) z.mem (result tab f x) := by
  intro P
  obtain ⟨s,pre,hs⟩ := start_tile h
  obtain ⟨u,passes,hu⟩ := loop (device rows count packed heap f) hs
  let v := middle tab f x
  let m := image tab f c v P.init
  let y : State (Id rows count) := ⟨u.thread,m⟩
  have filled : Resident tab f c v m := resident _ _ _ _ _
  have run : Across P c s y :=
    Block.Spec.change passes (.refl _) ⟨fun _ _ => rfl,fun l hl => hu.1.agree filled l (.inr hl)⟩
  have ready : Staged tab f c v (lastPC f)
      (fun t => finalRegs f b p (limb c) (poly c) t.2.val) y := ⟨filled,hu.2⟩
  have first : Block.Spec P (blockOf c) 2 (inputs b f c (poly c)) (shared c) (initial P) y := by
    have go := pre.seq run (fun _ a b => (b a).elim) (hs.1.unchanged filled)
    have same : (fun l => shared c l ∨ bank c l) = shared c := by
      funext l
      exact propext ⟨fun h => h.elim id Or.inr,Or.inl⟩
    rw [same] at go
    exact go
  let dest := image tab f c v N
  have saved : Resident tab f c v dest := resident _ _ _ _ _
  have finalRow : rowWords b.dst (poly c) dest (lastValues tab f v) := image_row out
  obtain ⟨z,stores,hz,mem⟩ := end_tile h ready finalRow (fun _ => image_fixed) free
  refine ⟨z,?_,hz,mem.symm ▸ finalRow⟩
  have go := first.seq stores (fun l r n => image_fixed (r.resolve_right fun a => n (.inr a)))
    (fun l w _ => by rw [mem]; exact filled.agree saved l w)
  exact go.inputs fun l r => r.elim id fun h => h.elim (fun r => .inl (fixed_source _ r))
    (fun r => .inr (.inr r))

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
