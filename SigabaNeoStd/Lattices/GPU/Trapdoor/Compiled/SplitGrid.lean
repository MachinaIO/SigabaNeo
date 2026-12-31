import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitRounds

/-!
# Full execution of the split norm grid and its block write sets
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp
open WorkLayout
open NormV (reads save Group args_read)
open Refill (liveAt)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {c : Group w} {t : NormV.Id w} {s : Thread}

theorem lastRound (h : Input base w draw work heap d) {f : Files ((4*w)*1*1)}
    (ready : Pass.Ready (machine base w draw work heap) c
      ⟨f,memory base w draw work heap d 2⟩ (area c)
      (Pass.Reduced highResult (d.terms w 2 c) (carried d base w work c))) :
    let P := machine base w draw work heap
    let M := memory base w draw work heap d 2
    ∃ g : Files ((4*w)*1*1), Block.Spec P (blockOf c) 2 (area c) (column base w work 2 c)
      ⟨f,M⟩ ⟨g,M⟩ ∧ ∀ t, blockOf c t → finished P t (g t) := by
  intro P M
  have paths : ExitPaths P c blank (column base w work 2 c) f M M := by
    intro w
    obtain ⟨u,run,tail⟩ := ready w
    refine ⟨u,run,?_⟩
    intro t ht
    obtain ⟨s,p,hs⟩ := tail t ht
    obtain ⟨z,k,hz⟩ := halt h ht.1 hs
    exact ⟨z,Block.Spec.inputs (p.before k) (fun _ e => e.elim),hz⟩
  obtain ⟨g,go,hg⟩ := paths.complete (layout base w draw work heap) (fun _ e => duo_shared e)
  exact ⟨g,go.inputs (fun _ e => e.resolve_right id),hg⟩

theorem footprint (base w : ℕ) (draw work : Buffer) (c : Group w) :
    (fun l => (((issued (save w draw) c l ∨ area c l) ∨ column base w work 0 c l ∨ area c l) ∨
      column base w work 1 c l ∨ area c l) ∨ column base w work 2 c l) =
    touched (save w draw) (columns base w work) c := by
  funext l
  rw [touched,columnSet]
  apply propext
  tauto

theorem closed (h : Input base w draw work heap d) (c : Group w) :
    Closed (machine base w draw work heap) c (reads base w draw work)
      (touched (save w draw) (columns base w work) c) (memory base w draw work heap d 2) := by
  obtain ⟨g,p,hg⟩ := lowRound h c
  obtain ⟨f,q,hf⟩ := crossRound h hg
  obtain ⟨a,k,ha⟩ := highRound h hf
  obtain ⟨z,r,hz⟩ := lastRound h ha
  have first := p.seq q
    (fun l e hn => preserved base w draw work heap d 0 l (e.resolve_left (fun b => hn (.inr b))))
    (fun _ e hn => keepsDraw (e.resolve_right (fun b => hn (.inr b))))
  have second := first.seq k
    (fun l e hn => preserved base w draw work heap d 1 l (e.resolve_left (fun b => hn (.inl (.inr b)))))
    (by
      rintro l ((e|e)|e|e) hn
      · exact keepsDraw e
      · exact False.elim (hn (.inr e))
      · exact fixed e
      · exact False.elim (hn (.inr e)))
  have run := second.seq r (fun _ e hn => False.elim (hn (.inr (.inr e)))) (fun _ _ _ => rfl)
  erw [footprint base w draw work c] at run
  refine ⟨z,run.inputs ?_,hz⟩
  rintro l (((e|e)|e)|e)
  · exact .inl e
  · exact e.elim (fun a => .inr (.inl (.inr a))) (fun a => .inl (args_read base w _ _ _ a))
  · exact e.elim (fun a => .inr (.inl (.inr a))) (fun a => .inl (args_read base w _ _ _ a))
  · exact .inr (.inl (.inr e))

theorem execute (h : Input base w draw work heap d) :
    Completed (machine base w draw work heap) (writes base w draw work)
      (memory base w draw work heap d 2) :=
  allBlocks (separate h.apart) (closed h)

variable {z : State (NormV.Id w)}

theorem values (out : Output (machine base w draw work heap) (writes base w draw work)
    (memory base w draw work heap d 2) z) {i : ℕ} (hi : i < w*1024) :
    available draw z.mem (imageIndex w+i) (d.image base i) :=
  NormV.savedValue (saved base w draw work heap d 2) out hi

theorem parts (h : Input base w draw work heap d)
    (out : Output (machine base w draw work heap) (writes base w draw work)
      (memory base w draw work heap d 2) z) {j : ℕ} (hj : j < 3) (c : Group w) :
    available work z.mem (pitch base w+tile w j c) (Reduction.block (d.terms w j c)) := by
  rw [← term]
  exact readPair (T := NormV.Id w) (f := chunks (d.columns w)) (partials h 2) out _
    ⟨(c,0),fun _ e => .inr ⟨j,hj,e⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
