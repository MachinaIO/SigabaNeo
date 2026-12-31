import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolve
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArgumentsSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarNumeratorSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientResultSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCompareSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarFlagSites

/-!
# The three exact comparison sites in the decoded samplers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Choice (FiniteLane Path)

def white : Site := ⟨Arguments.white,Numerator.white,Compare.white⟩

theorem white_code : Code white white_kernel := by
  refine ⟨?_,Arguments.white_valid,Arguments.white_code,Arithmetic.white_code,
    Numerator.white_code,Quotient.Result.white_code,Cutoff.white_call,Compare.white_code⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i hi => by interval_cases i <;> rfl,by decide,rfl,rfl⟩

def gadgetA : Site := ⟨Arguments.gadgetA,Numerator.gadgetA,Compare.gadgetA⟩

theorem gadgetA_code : Code gadgetA gadget_kernel := by
  refine ⟨?_,Arguments.gadgetA_valid,Arguments.gadgetA_code,Arithmetic.gadgetA_code,
    Numerator.gadgetA_code,Quotient.Result.gadgetA_code,Cutoff.gadget0_call,Compare.gadgetA_code⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i hi => by interval_cases i <;> rfl,by decide,rfl,rfl⟩

def gadgetB : Site := ⟨Arguments.gadgetB,Numerator.gadgetB,Compare.gadgetB⟩

theorem gadgetB_code : Code gadgetB gadget_kernel := by
  refine ⟨?_,Arguments.gadgetB_valid,Arguments.gadgetB_code,Arithmetic.gadgetB_code,
    Numerator.gadgetB_code,Quotient.Result.gadgetB_code,Cutoff.gadget1_call,Compare.gadgetB_code⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i hi => by interval_cases i <;> rfl,by decide,rfl,rfl⟩

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc}
  {u : Lanes lanes gx gy gz} {k : KDecoded} {R : Loc → Prop} {M N : Mem} {l : Loc}
  {s : Thread} {x : ℕ → ℕ}


/-- The full-warp ballot observes the Boolean. The next iteration and
the store still have the live low registers of the caller. -/
structure Ballot (b : Bool) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = 2220
  reject : z.regs 2019 = some (!b).toNat
  accept : z.regs 2020 = some b.toNat
  mask : z.regs 2021 = some 4294967295
  kept : ∀ r < 153, z.regs r = s.regs r

theorem white_run (hx : Bounds x) (safe : s.fault = false) (pc : s.pc = 176)
    (input : ∀ i < 11, s.val (((shape lanes gx gy gz args heap).prog white_kernel).env u)
      (white.pack.src i) = some (x i))
    (read : ∀ l, Depot.whole white.f u l → R l) :
    FiniteLane ((shape lanes gx gy gz args heap).prog white_kernel) u R M
      (after white.f u x M) s (Ballot (accept x) s) (Depot.whole white.f u) := by
  apply run white_code hx rfl safe pc input read
  intro b h
  obtain ⟨y,z,p,d,e⟩ := Flag.white_exit (P := (shape lanes gx gy gz args heap).prog white_kernel)
    (t := u) (R := R) (M := after white.f u x M) (N := after white.f u x M)
    (b := accept x) rfl h.safe h.line h.flag
  refine Choice.Path.plain p.path ⟨e.safe,e.line,e.reject,e.accept,e.mask,?_⟩
  intro r hr
  refine (e.keep r (.inl (hr.trans (by decide)))).trans
    ((d.keep r ?_).trans (h.kept r (hr.trans (by decide)) (by simp [white,Arguments.white])))
  exact ⟨hr.ne,.inl (hr.trans (by decide)),(hr.trans (by decide)).ne,(hr.trans (by decide)).ne,
    by simp [Flag.white]⟩

structure Shuffle (g : Flag.Shuffle) (b : Bool) (s z : Thread) (low : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = g.stop
  operand : z.regs g.operand = some b.toNat
  kept : ∀ r < low, r ≠ 40 → (∀ d, g.side = some d → r ≠ d.1) → z.regs r = s.regs r

theorem gadgetA_run (hx : Bounds x)
    (safe : s.fault = false) (pc : s.pc = 439)
    (input : ∀ i < 11, s.val (((shape lanes gx gy gz args heap).prog gadget_kernel).env u)
      (gadgetA.pack.src i) = some (x i))
    (read : ∀ l, Depot.whole gadgetA.f u l → R l) :
    FiniteLane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M
      (after gadgetA.f u x M) s (fun z => Shuffle Flag.gadgetShuffleA (accept x) s z 362)
      (Depot.whole gadgetA.f u) := by
  apply run gadgetA_code hx rfl safe pc input read
  intro b h
  apply Flag.gadgetA_exit (b := accept x) (hc := rfl) h.safe h.line h.flag
  intro y z p e
  refine Choice.Path.plain (Lane.nil z) ⟨e.safe,e.line,e.operand,?_⟩
  intro r hr ne ht
  have cc : gadgetA.pack.cc ≠ some r := fun h => ne (Option.some.inj h.symm)
  refine (e.keep r (hr.trans (by decide)).ne ht).trans
    ((p.keep r ?_).trans (h.kept r (hr.trans (by decide)) cc))
  exact ⟨hr.ne,.inl (hr.trans (by decide)),(hr.trans (by decide)).ne,(hr.trans (by decide)).ne,cc⟩

theorem gadgetB_run {v : ℕ} (side : s.regs 2574 = some v) (hx : Bounds x)
    (safe : s.fault = false) (pc : s.pc = 2902)
    (input : ∀ i < 11, s.val (((shape lanes gx gy gz args heap).prog gadget_kernel).env u)
      (gadgetB.pack.src i) = some (x i))
    (read : ∀ l, Depot.whole gadgetB.f u l → R l) :
    FiniteLane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M
      (after gadgetB.f u x M) s (fun z => Shuffle Flag.gadgetShuffleB (accept x) s z 2570 ∧ z.regs 193 = some v)
      (Depot.whole gadgetB.f u) := by
  apply run gadgetB_code hx rfl safe pc input read
  intro b h
  apply Flag.gadgetB_exit (b := accept x) (hc := rfl) h.safe h.line h.flag
    ((h.kept 2574 (by decide) (by decide)).trans side)
  intro y z p e copy
  refine Choice.Path.plain (Lane.nil z) ⟨⟨e.safe,e.line,e.operand,?_⟩,copy⟩
  intro r hr ne ht
  have cc : gadgetB.pack.cc ≠ some r := fun h => ne (Option.some.inj h.symm)
  refine (e.keep r (hr.trans (by decide)).ne ht).trans
    ((p.keep r ?_).trans (h.kept r (hr.trans (by decide)) cc))
  exact ⟨hr.ne,.inl (hr.trans (by decide)),(hr.trans (by decide)).ne,(hr.trans (by decide)).ne,cc⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
