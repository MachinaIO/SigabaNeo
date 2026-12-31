import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Leader
import SigabaNeoStd.GPU.PTX.Block.MaximumPrefix
import SigabaNeoStd.GPU.PTX.Block.MaximumGrid
import SigabaNeoStd.GPU.PTX.Block.MaximumLift

/-!
# Interleaved block sums with a final atomic maximum

Every warp runs its own suffix as soon as it has finished its shuffles.
The leader can publish before other warps exit or other CTAs reach their
barriers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 440000

open Maximum

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {i : Fin 8} {rs : SymRegs} {v : ℕ → ℤ} {N : Mem}
    {w : Word} {cap : ℕ} {result : CTA n → ℕ} {f : Files n}

def Update (P : Machine (CTA n)) (p : Ports) (c : Fin n) (rs : SymRegs)
    (v : ℕ → ℤ) (N : Mem) (w : Word) (result : CTA n → ℕ) :=
  ∀ t, blockOf c t → ∀ s z, Abs s p.result.pc (regs p p.result t.2.val z rs) →
    (t.2.val = 0 → z = Reduction.block v) →
      Maximum.Path P t w blank N N (halt P t) s blank (result t)

theorem Remaining.update (a : Remaining P p c i rs v f N)
    (post : Update P p c rs v N w result) (le : ∀ t, result t ≤ cap) :
    Run P (warpOf c i) 1 w cap result blank blank ⟨f,N⟩ N := by
  classical
  let I := {t : CTA n // warpOf c i t}
  have parts : Partition (warpOf c i) blank blank (fun (j : I) t => t = j.val)
      (fun _ => blank) (fun _ => blank) :=
    ⟨fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.property⟩,
      fun _ _ _ b d => Subtype.ext (b.symm.trans d),fun _ _ => id,fun _ => by simp [blank],
      fun _ _ _ h => h.elim⟩
  refine Run.promote (r := 0) (Run.parallel parts (by simp [blank]) ?_) (by decide)
  · intro j
    obtain ⟨s,z,head,hs,hz⟩ := a j.val j.property
    have path := Maximum.Path.before head (post _ j.property.1 _ z hs hz)
    exact Maximum.Path.run (x := ⟨f,N⟩) path (fun _ h => h.elim) (fun _ h => h.elim)
      (fun _ _ h => h.elim) (le j.val)

theorem Gather.update (b : Gather C p rs) (dev : Device P C) (snap : Snapshot c v N)
    (hs : ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs))
    (post : Update P p c rs v N w result) (le : ∀ t, result t ≤ cap)
    (sep : ∀ l, area c l → ¬w.owns l) :
    Run P (blockOf c) 2 w cap result (area c) blank ⟨f,N⟩ N := by
  have parts : Partition (blockOf c) (area c) blank (warpOf c)
      (fun _ => area c) (fun _ => blank) :=
    ⟨fun t => ⟨fun h => ⟨warpId t.2,h,rfl⟩,fun ⟨_,h⟩ => h.1⟩,
      fun _ _ _ a b => Fin.ext (a.2.symm.trans b.2),fun _ _ => id,
      fun _ => by simp [blank],fun _ _ _ h => h.elim⟩
  refine Run.promote (r := 1) (Run.parallel parts ?_ ?_) (by decide)
  · exact fun l h e => sep l (e.resolve_right (fun k => k.elim)) h
  · intro i
    obtain ⟨u,r,hu⟩ := b.reduce dev snap hs i
    exact Run.before r (fun _ h => h.elim) (fun _ => id) (hu.update post le)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
