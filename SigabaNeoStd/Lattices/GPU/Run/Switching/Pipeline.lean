import SigabaNeoStd.Lattices.GPU.Run.Switching.Step
import SigabaNeoStd.GPU.PTX.Block.Barrier

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! A block at a register cut, with its current transform in shared
memory. Execution includes a full CTA rendezvous at every cut. -/

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {a : Tile} {b : Pass} {inv : Bool} {v : Values} {pc n : ℕ}
  {ρ σ : Coop.Regs p.grid} {y z w : State (GridId p)}

def uses (a : Tile) (c : ℕ) (l : Loc) := ro 1 l ∨ region "smem" a c l

structure Interval (P : Machine (GridId p)) (a : Tile) (c : Fin p.grid)
    (y z : State (GridId p)) : Prop where
  run : Spec P (blockOf c) 2 (uses a c) (region "smem" a c) y z
  fixed : ∀ l, ¬space "smem" c l → y.mem l = z.mem l

theorem Interval.seq (f : Interval P a c y z) (g : Interval P a c z w) :
    Interval P a c y w := by
  refine ⟨f.run.overwrite g.run ?_, fun l h => (f.fixed l h).trans (g.fixed l h)⟩
  intro l h k
  exact f.fixed _ (fun hs => hs.free (h.resolve_right k))

def barrier (m : Mode) (pc : ℕ) :=
  (code m)[pc]? = some (none,.bar (.imm 0) (.imm 0) .sync)

theorem Step.run (D : Device p P x L) (f : Step p P x L inv b pc n ρ σ)
    (cut : barrier m (pc+n)) (ac : active p inv c)
    (h : At c y pc ρ) (mem : Stable P y.mem) (hs : holds "smem" b.tile c v y.mem) :
    ∃ z, Interval P b.tile c y z ∧ At c z (pc+n+1) σ ∧ Stable P z.mem ∧
      holds "smem" b.tile c (Switching.stage (p.weights inv c) inv c b v) z.mem := by
  let result := Switching.stage (p.weights inv c) inv c b v
  let N := install "smem" b.tile c result y.mem
  have next : holds "smem" b.tile c result N := installed "smem" _ _ _ _
  have one (i : Fin 256) :=
    f (c,i) _ v y.mem N ⟨D,ac,mem,hs,next⟩ (h (c,i) rfl)
  choose r go post using one
  let stop : State (GridId p) := ⟨fun t => r t.2,N⟩
  have hc : At c stop (pc+n) σ := by
    rintro ⟨d,i⟩ (rfl : d = c)
    exact post i
  have ready := hc.cta D.codeEq cut
  refine ⟨advance stop,⟨Spec.blockSync ?_ D.geometry ready,
    fun _ k => unchanged _ _ k⟩,hc.resume,mem.install _ _ _,next⟩
  refine blockLanes D.geometry (fun t l => ro 1 l ∨ b.fan "smem" c t.2 l)
    (fun t => b.fan "smem" c t.2) (fun t _ _ e => e.imp_right (Pass.fan.space t.2.isLt))
    ?_ ?_ ?_ (fun t ht => .inr ⟨.cta,by decide,(ready t ht).2⟩)
  · intro l
    rw [Pass.fan.cover]
    exact ⟨fun ⟨j,hj⟩ => ⟨(c,j),rfl,hj⟩,fun ⟨t,_,ht⟩ => ⟨t.2,ht⟩⟩
  · intro t u ht hu l ft fu
    have k := (ft.space t.2.isLt).space.free
    exact Prod.ext (Eq.trans ht (Eq.symm hu)) (Fin.ext (Pass.fan.unique t.2.isLt u.2.isLt
      ft (fu.elim (fun r => r.resolve_left k) id)))
  · rintro ⟨d,i⟩ (rfl : d = c)
    exact go i

/-- A chain keeps the table constant and passes the written snapshot
from each actual instruction interval to its successor. -/
def Chain (p : Param m) (P : Machine (GridId p)) (x : Data) (L : Layout m)
    (a : Tile) (inv : Bool) (bs : List Pass) (pc last : ℕ) (ρ σ : Coop.Regs p.grid) :=
  Device p P x L → ∀ {c : Fin p.grid} {v : Values} {y : State (GridId p)},
    active p inv c → At c y pc ρ → Stable P y.mem → holds "smem" a c v y.mem →
    ∃ z, Interval P a c y z ∧ At c z last σ ∧ Stable P z.mem ∧
      holds "smem" a c (stages (p.weights inv c) inv c bs v) z.mem

theorem Chain.last (f : Step p P x L inv b pc n ρ σ)
    (tile : b.tile = a) (cut : barrier m (pc+n)) :
    Chain p P x L a inv [b] pc (pc+n+1) ρ σ := by
  subst a
  intro D c v y ac atY mem data
  exact f.run D cut ac atY mem data

theorem Chain.cons {bs : List Pass} {last : ℕ} {τ : Coop.Regs p.grid}
    (f : Step p P x L inv b pc n ρ σ)
    (tile : b.tile = a) (cut : barrier m (pc+n))
    (g : Chain p P x L a inv bs (pc+n+1) last σ τ) :
    Chain p P x L a inv (b::bs) pc last ρ τ := by
  subst a
  intro D c v y ac atY mem data
  obtain ⟨z,i,atZ,memZ,vZ⟩ := f.run D cut ac atY mem data
  obtain ⟨w,j,atW,memW,vW⟩ := g D ac atZ memZ vZ
  exact ⟨w,i.seq j,atW,memW,vW⟩

end SigabaNeo.Lattices.GPU.Switching
