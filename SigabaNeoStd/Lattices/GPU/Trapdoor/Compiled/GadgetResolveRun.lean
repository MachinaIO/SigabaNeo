import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResolve

/-!
# The slow path returns the comparison bit and the advanced cursor
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Exact
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Scalar Scalar.Resolve
open Choice (FiniteLane Path)

variable {base w lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc}
  {u : Lanes lanes gx gy gz} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {x : ℕ → ℕ}

structure Result (b : Bool) (v : ℕ) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = 2606
  operand : z.regs 2341 = some b.toNat
  moved : z.regs 142 = some v
  kept : ∀ r < 455, r ≠ 145 → r ≠ 142 → z.regs r = s.regs r

theorem resolve {v : ℕ} (side : s.regs 459 = some v) (hx : Bounds x)
    (safe : s.fault = false) (pc : s.pc = 559)
    (input : ∀ i < 11, s.val (((shape lanes gx gy gz args heap).prog (kernel base w)).env u)
      (site.pack.src i) = some (x i))
    (read : ∀ l, Depot.whole site.f u l → R l) :
    FiniteLane ((shape lanes gx gy gz args heap).prog (kernel base w)) u R M
      (after site.f u x M) s (Result (accept x) v s) (Depot.whole site.f u) := by
  apply Resolve.run (code base w) hx rfl safe pc input read
  intro b h
  have kept : flag.Kept 459 :=
    ⟨by decide,.inl (by decide),by decide,by decide,by decide⟩
  have src := (h.kept 459 (by decide) (by decide)).trans side
  refine Flag.Shuffle.exit (flag_code base w) flag_wf (shuffle_code base w)
    rfl rfl rfl h.safe h.line h.flag ?_ ?_
  · intro d e
    cases e
    exact ⟨kept,v,src⟩
  intro y z p e
  refine Choice.Path.plain (Lane.nil z) ⟨e.safe,e.line,e.operand,?_,?_⟩
  · exact (e.moved (142,459) rfl).trans ((p.keep _ kept).trans src)
  intro r hr ne ht
  have cc : site.pack.cc ≠ some r := fun h => ne (Option.some.inj h.symm)
  refine (e.keep r (hr.trans (by decide)).ne (fun d he => ?_)).trans
    ((p.keep r ?_).trans (h.kept r (hr.trans (by decide)) cc))
  · cases he; exact ht
  exact ⟨hr.ne,.inl (hr.trans (by decide)),(hr.trans (by decide)).ne,(hr.trans (by decide)).ne,cc⟩

theorem merge {T : Type} {P : Machine T} {t : T} {b : Bool}
    (hc : (P.env t).code = (kernel base w).body)
    (safe : s.fault = false) (line : s.pc = 2605) (flag : s.regs 455 = some b.toNat) :
    ∃ z, Prefix P t R M N (kernel base w).body s 2606 z ∧ shuffle.Ready b s z :=
  Flag.Shuffle.run (shuffle_code base w) hc safe line flag

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Exact
