import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteWrite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing

/-!
# The output store and the round counter in white

White runs instructions 2221 to 2238 after the ballot of instruction 2220. The ballot is in
register 2022, the bits of the earlier lanes in 19, the rejection flag in 2019, the first
output word of the warp in 13, the output in 5 and the sample in 39. Register 26 counts the
samples and register 24 the rounds. Register 25 receives register 149 unless the warp leaves
through instruction 2256. The scratch registers are 2023 to 2033.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Write
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie (count)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def white : Site := ⟨2221,2022,19,2019,13,5,39,149,26,24,25,2023,2256,25⟩

theorem white_code (sh w : ℕ) : Code white (listing sh w) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N : Mem}
  {s : Thread} {m l k u n f d x v : ℕ}

/-- Instructions 2221 to 2238 of white. A lane with a clear rejection flag and a rank below
128 writes the eight bytes of its sample, and any other lane writes nothing. Registers 24 to
26 and 2023 to 2033 are the only ones that change, and register 25 changes only below the
capacity. -/
theorem white_run {sh g : ℕ} (hc : (P.env t).code = listing sh g)
    (h : Start white s m l k u n f d x)
    (put : Stores k u m l → s.regs 39 = some v ∧
      Store (P.env t) N (.sp .global) 8 (d + 8*slot f u m l) v W) :
    ∃ z, Lane P t R M N s z (if Stores k u m l then W else blank) ∧ z.fault = false ∧
      (∀ r, (r < 2023 ∨ 2034 ≤ r) → r ≠ 26 → r ≠ 24 → r ≠ 25 → z.regs r = s.regs r) ∧
      z.regs 26 = some (u + count m) ∧ z.regs 24 = some (n+1) ∧
      ((127 < u + count m ∧ z.pc = 2256 ∧ z.regs 25 = s.regs 25) ∨
        (u + count m ≤ 127 ∧ n+1 < 24 ∧ z.pc = 25 ∧ z.regs 25 = some x) ∨
        (u + count m ≤ 127 ∧ 24 ≤ n+1 ∧ z.pc = 2239 ∧ z.regs 25 = some x)) := by
  obtain ⟨z,path,safe,frame,res⟩ := run (R := R) (M := M) (white_code sh g) hc h put
  refine ⟨z,path,safe,frame,?_⟩
  cases res with
  | cap high pc used round next => exact ⟨used,round,.inl ⟨high,pc,next⟩⟩
  | head fit lt pc used round next => exact ⟨used,round,.inr (.inl ⟨fit,lt,pc,next⟩)⟩
  | last fit ge pc used round next => exact ⟨used,round,.inr (.inr ⟨fit,ge,pc,next⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Write
