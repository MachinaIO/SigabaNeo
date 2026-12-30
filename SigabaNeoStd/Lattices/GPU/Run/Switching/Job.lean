import SigabaNeoStd.Lattices.GPU.Run.Switching.Separate
import SigabaNeoStd.Lattices.GPU.Run.Switching.Third

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


open Coop

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


theorem thirdFits (c : Fin p.grid) : Conforms .column 6 c (thirdRoute p c) := by
  unfold thirdRoute
  split
  · exact .idle
  · exact .through (fun _ h => .inr ⟨rfl,_,h⟩)

variable {h : Bool} {k b i' j' : ℕ} {ρ σ : Regs p.grid} {a : Tile}
  {prev : Gate P (!h)} {next : Link P h i' j' ρ σ} {q : Fin p.grid → Route}
  {v : Values} {M N : Mem}

def job (prev : Gate P (!h)) (next : Link P h i' j' ρ σ) (q : Fin p.grid → Route)
    (k : ℕ) (v : Values) (M : Mem) : Job P h where
  prev := prev
  next := next.gate
  live := true
  read c := (q c).read c
  write c := (q c).write k c
  result c := (q c).result k c
  written c := (q c).written _ _
  source := M
  target := record P.init k v

theorem job.input (c : Fin p.grid) : (job prev next q k v M).Input c M :=
  fun _ _ => rfl

theorem job.load (fixed : Stable P M) (h : (job prev next q k v M).Input c N) :
    Stable P N :=
  fun l e => (fixed _ e).trans (h l ((q c).keep c _ e))

theorem job.save (fixed : Stable P M) (w : isWritableAllocIdx 1 k = true)
    (fit : Conforms a k c (q c)) (out : (job prev next q k v M).Output c N) : Stable P N := by
  intro l e
  exact (fixed _ e).trans (out.old l ((q c).keep c _ e) (fun f => (fit.writes f).free w e))

theorem job.has (out : (job prev next q k v M).Output c N)
    (inc : ∀ l, piece k b l → (q c).result k c l) : hasWord N k b (v b) :=
  (recorded P.init k b v).copy (fun l e => out.new l (inc _ e))

theorem job.body (D : Device p P x L) {y : State (GridId p)}
    (run : Result P c (q c) k v i' ρ y) : (job prev next q k v M).Body c y := by
  obtain ⟨z,go,stored,stop⟩ := run
  obtain ⟨f,ready⟩ := next.enter D.geometry go stop
  exact ⟨Block.advance z,f,stored,ready⟩

theorem job.data {d : ℕ} {u : Values} {n : ℕ}
    (localRead : ∀ l, strip a n d l → (q c).read c l)
    (h : (job prev next q k v M).Input c N) (data : Contains a n d u M) :
    Contains a n d u N :=
  data.copy (fun l e => h l (localRead _ e))

theorem job.resume {f : ℕ} {r : Regs p.grid} {start : Link P (!h) f b r σ}
    {ω : Regs p.grid} {last : Link P h i' j' ρ ω}
    (D : Device p P x L) (fixed : Stable P M)
    (run : ∀ (c : Fin p.grid) (y : State (GridId p)), (job start.gate last q k v M).Input c y.mem → Stable P y.mem →
      At c y (b+1) σ → Result P c (q c) k v i' ρ y) :
    (job start.gate last q k v M).Resume := by
  intro c z inc ready
  exact job.body D (run c (Block.advance z) inc (job.load fixed inc) (start.leave ready))

end SigabaNeo.Lattices.GPU.Switching
