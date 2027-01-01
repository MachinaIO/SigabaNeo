import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolve
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArgumentsSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarNumeratorSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientResultSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCompareSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarFlagSites

/-!
# Exact comparison in the white sampler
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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Resolve
