import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ParallelBlocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttLoops
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOwnership
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseOutput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardOutput

/-!
# Writing one row of the transform and exiting all 256 threads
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

theorem rows_cover {v : Buffer} {j : ℕ} {l : Loc} {d : Fin (1*rows*count)} :
    rowBytes v j l ↔ ∃ t : Id rows count, blockOf d t ∧ written (outputWrites v j t.2.val) l := by
  rw [← output_iff]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨(d,⟨g,hg⟩),rfl,h⟩,fun ⟨t,_,h⟩ => ⟨_,t.2.isLt,h⟩⟩

private theorem output_lane (t : Id rows count) (h : Input packed heap f t.1 b tab x)
    (m : Resident tab f t.1.val y M) (out : rowWords b.dst (poly t.1) N (lastValues tab f y))
    (same : ∀ l, fixedInputs b f l → (machine rows count packed heap f).init l = M l)
    (free : ∀ l, rowBytes b.dst (poly t.1) l → ¬fixedInputs b f l) :
    let P := machine rows count packed heap f
    ∀ a, Abs a (lastPC f) (finalRegs f b p (limb t.1) (poly t.1) t.2.val) →
      ∃ z, Lane P t (outputReads b f t.1.val) M N a z
        (written (outputWrites b.dst (poly t.1) t.2.val)) ∧
        z.pc = (P.env t).code.length ∧ z.fault = false := by
  cases f
  · exact Inverse.drain t h m out same free
  · exact Forward.drain t h m out same free

theorem end_tile (h : Input packed heap f c b tab x) {s : State (Id rows count)}
    (last : Staged tab f c y (lastPC f)
      (fun t => finalRegs f b p (limb c) (poly c) t.2.val) s)
    (out : rowWords b.dst (poly c) N (lastValues tab f y))
    (same : ∀ l, fixedInputs b f l → (machine rows count packed heap f).init l = s.mem l)
    (free : ∀ l, rowBytes b.dst (poly c) l → ¬fixedInputs b f l) :
    let P := machine rows count packed heap f
    ∃ z, Block.Spec P (blockOf c) 2 (outputReads b f c) (rowBytes b.dst (poly c)) s z ∧
      stopped P c z ∧ z.mem = N := by
  classical
  intro P
  have one (t : Id rows count) (ht : blockOf c t) :
      ∃ z, Lane P t (outputReads b f c) s.mem N (s.thread t) z
        (written (outputWrites b.dst (poly c) t.2.val)) ∧
        z.pc = (P.env t).code.length ∧ z.fault = false := by
    change t.1 = c at ht
    subst c
    exact output_lane t h last.1 out same free _ (last.2 t rfl)
  choose v go ok using one
  let z : State (Id rows count) := ⟨fun t => if h : blockOf c t then v t h else s.thread t,N⟩
  have hz (t) (h : blockOf c t) : z.thread t = v t h := dite_eq_left h
  have stop : stopped P c z := by
    intro t ht
    rw [hz t ht]
    exact ok t ht
  refine ⟨z,?_,stop,rfl⟩
  refine blockLanes (device rows count packed heap f).geom
    (fun _ => outputReads b f c) (fun t => written (outputWrites b.dst (poly c) t.2.val))
    (fun _ _ _ => id) (fun _ => rows_cover) ?_ ?_ (fun t ht => .inl (stop t ht).1)
  · intro t u ht hu l w r
    have row := output_iff.mp ⟨_,t.2.isLt,w⟩
    exact Prod.ext (ht.trans (Eq.symm hu)) (Fin.ext
      (output_unique t.2.isLt u.2.isLt w (r.resolve_left (output_free free row))))
  · intro t ht
    rw [hz t ht]
    exact go t ht

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
