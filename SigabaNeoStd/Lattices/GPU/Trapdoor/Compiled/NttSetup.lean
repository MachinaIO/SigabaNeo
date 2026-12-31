import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttLoops
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOwnership

/-!
# From kernel entry to the first block barrier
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

/-- Exactly 8192 bytes, private to this block. -/
def shared (c : ℕ) := footprint c (bank c)

theorem staging_free {d g j : ℕ} {l : Loc} (a : staging d g l) : ¬source b f j l := by
  obtain ⟨_,_,s⟩ := staging_slots.mp a
  exact slot_free s

theorem shared_source {d j : ℕ} {l : Loc} (a : shared d l) : ¬source b f j l := by
  obtain ⟨_,_,s⟩ := staging_iff.mpr (Or.symm a)
  exact staging_free s

theorem shared_iff {d : Fin (1*rows*count)} {l : Loc} :
    shared d l ↔ ∃ t : Id rows count, blockOf d t ∧ staging d t.2.val l := by
  change (tables d l ∨ bank d l) ↔ _
  rw [or_comm,← staging_iff]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨(d,⟨g,hg⟩),rfl,h⟩, fun ⟨t,_,h⟩ => ⟨_,t.2.isLt,h⟩⟩

private theorem coefficients (t : Id rows count) (h : Input packed heap f t.1 b tab x)
    (n : Resident tab f t.1.val (firstValues tab f x) N) :
    let P := machine rows count packed heap f
    let j := poly t.1
    let z := limb t.1
    ∀ a, Abs a (if f then 92 else 93) (coordinatesRegs f b p z j t.2.val) →
      ∃ a', Lane P t (source b f j) P.init N a a' (written (dataWrites t.1.val t.2.val)) ∧
        Abs a' (if f then 294 else 170) (finalRegs f b p z j t.2.val) := by
  cases f
  · exact Inverse.fill t h n
  · exact Forward.fill t h n

theorem setup (t : Id rows count) (h : Input packed heap f t.1 b tab x)
    (n : Resident tab f t.1.val (firstValues tab f x) N) :
    let P := machine rows count packed heap f
    ∃ z, Lane P t (source b f (poly t.1)) P.init N (P.env t).start z
        (staging t.1.val t.2.val) ∧
      Abs z (firstPC f) (entryRegs f b p (limb t.1) (poly t.1) t.2.val) := by
  intro P
  obtain ⟨a₀,l₀,h₀⟩ := header_run (N := N) h.admit t h.range h.fields
  obtain ⟨a₁,l₁,h₁⟩ := stageRoots t h n a₀ h₀
  obtain ⟨a₂,l₂,h₂⟩ := coordinates_run (N := N) t h a₁ h₁
  obtain ⟨a₃,l₃,h₃⟩ := coefficients t h n a₂ h₂
  obtain ⟨z,l₄,h₄⟩ := to_first (packed := packed) (heap := heap) (M := P.init) (N := N)
    (p := p) (b := b) (f := f) t h₃
  have sub : ∀ l, fixedInputs b f l → source b f (poly t.1) l := fixed_source
  have pre := Block.Spec.inputs l₀ (S := fixedInputs b f) (fun _ => Or.inl)
  refine ⟨z,leaving ?_ l₄,h₄⟩
  exact Lane.append (Block.Spec.inputs (Lane.before pre l₁) sub) (l₂.before l₃)
    (fun _ w => staging_free (d := t.1.val) (g := t.2.val) (.inl w))

theorem start_tile (h : Input packed heap f c b tab x) :
    let P := machine rows count packed heap f
    ∃ z, Block.Spec P (blockOf c) 2 (source b f (poly c)) (shared c) (initial P) z ∧
      Staged tab f c (firstValues tab f x) (firstPC f+1)
        (fun t => entryRegs f b p (limb c) (poly c) t.2.val) z := by
  classical
  intro P
  let a := firstValues tab f x
  let m := image tab f c a P.init
  have post : Resident tab f c a m := resident _ _ _ _ _
  have one (t : Id rows count) (ht : blockOf c t) :
      ∃ z, Lane P t (source b f (poly c)) P.init m (P.env t).start z (staging c t.2.val) ∧
        Abs z (firstPC f) (entryRegs f b p (limb c) (poly c) t.2.val) := by
    change t.1 = c at ht
    subst c
    exact setup t h post
  choose v go ok using one
  let z : State (Id rows count) := ⟨fun t => if h : blockOf c t then v t h else (P.env t).start,m⟩
  have hz (t) (h : blockOf c t) : z.thread t = v t h := dite_eq_left h
  have frozen : Staged tab f c a (firstPC f)
      (fun t => entryRegs f b p (limb c) (poly c) t.2.val) z := by
    refine ⟨post,fun t ht => ?_⟩
    rw [hz t ht]
    exact ok t ht
  have d := device rows count packed heap f
  have ready : Ready P c z .cta := frozen.2.cta d.code (by cases f <;> rfl)
  refine ⟨advance z,Block.Spec.blockSync ?_ d.geom ready,frozen.resume⟩
  refine blockLanes d.geom (fun _ => source b f (poly c)) (fun t => staging c t.2.val)
    (fun _ _ _ => id) (fun _ => shared_iff) ?_ ?_
    (fun t ht => .inr ⟨.cta,by decide,(ready t ht).2⟩)
  · intro t u ht hu l w r
    exact Prod.ext (ht.trans (Eq.symm hu)) (Fin.ext
      (staging_unique t.2.isLt u.2.isLt w (r.resolve_left (staging_free w))))
  · intro t ht
    rw [hz t ht]
    exact go t ht

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
