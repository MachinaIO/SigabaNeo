import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostSite

/-!
# The four rows of an iteration of the output loop of `gadget_kernel`

The loop is entered at instruction 5115 with its pointers at row `b+3`.

* Instructions 5115 to 5133 serve row `b`, with displacements of three rows back.
* Instructions 5134 to 5152 serve row `b+1`, two rows back.
* Instructions 5153 to 5171 serve row `b+2`, one row back.
* Instructions 5092 to 5110 serve row `b+3` at the pointers. They follow the
  backward branch at instruction 5174 and precede the pointer updates.

Each row is `Post.site` at the decoded instructions. The loop itself, its exit
test and the pointer updates are not treated here.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine launch Active)
variable {p : Params} {t : Id p} {s : Thread} {M N : Mem} {j b nw no nd x : ℕ} {d : ℤ}

theorem code₀ : Code 5115 4547 0 := ⟨rfl,Residue.code₁,rfl,rfl,rfl,rfl,rfl⟩

theorem code₁ : Code 5134 4564 1 := ⟨rfl,Residue.code₂,rfl,rfl,rfl,rfl,rfl⟩

theorem code₂ : Code 5153 4581 2 := ⟨rfl,Residue.code₃,rfl,rfl,rfl,rfl,rfl⟩

theorem code₃ : Code 5092 4530 3 := ⟨rfl,Residue.code₀,rfl,rfl,rfl,rfl,rfl⟩

/-- First instruction of the site of row `b+j`. -/
def start : ℕ → ℕ
  | 0 => 5115
  | 1 => 5134
  | 2 => 5153
  | _ => 5092

/-- The site of row `b+j` for each of the four offsets: nineteen instructions from
`start j`, with the loop pointers of row `b+3` kept. -/
theorem row (hj : j < 4)
    (apart_out : p.work.slot ≠ p.out.slot) (apart_draw : p.work.slot ≠ p.draw.slot)
    (act : Active t) (hb : b+j < Row.count) (admit : (launch p).Admits gadget_kernel)
    (work : p.work.Fits p.heap nw) (hw : span ≤ nw)
    (out : p.out.Fits p.heap no) (ho : Row.span ≤ no)
    (draw : p.draw.Fits p.heap nd) (hn : Row.span ≤ nd)
    (hd : -1024 ≤ d ∧ d ≤ 1024)
    (digit : p.out.initialized M 8 (Row.word t (b+j)) (ofInt 64 d))
    (noise : p.draw.initialized M 8 (Row.word t (b+j)) x)
    (res : p.work.initialized N 4 (residue t (b+j)) (d % 2013265921).toNat)
    (sum : p.out.initialized N 8 (Row.word t (b+j)) ((ofInt 64 d+x) % 2^64))
    (hs : Abs s (start j) (pointers t b)) :
    ∃ z, Lane (machine p) t (reads t (b+j)) M N s z (writes t (b+j)) ∧
      Abs z (start j+19) (pointers t b) := by
  interval_cases j
  · exact site code₀ Residue.runs₁ (by decide) (by decide) apart_out apart_draw act hb admit
      work hw out ho draw hn hd digit noise res sum hs
  · exact site code₁ Residue.runs₂ (by decide) (by decide) apart_out apart_draw act hb admit
      work hw out ho draw hn hd digit noise res sum hs
  · exact site code₂ Residue.runs₃ (by decide) (by decide) apart_out apart_draw act hb admit
      work hw out ho draw hn hd digit noise res sum hs
  · exact site code₃ Residue.runs₀ (by decide) (by decide) apart_out apart_draw act hb admit
      work hw out ho draw hn hd digit noise res sum hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
