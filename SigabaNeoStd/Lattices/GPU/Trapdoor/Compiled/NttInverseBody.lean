import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseBodyLanes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControlPass
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControlNext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition

/-!
# One group of a pass of the decoded inverse transform kernel

Instructions 216..337 of `ntt_inverse_kernel` are the body of the group loop of
a radix-4 pass. Thread `g` reads the four positions of its group and four
twiddles with their Shoup words, applies layers `s` and `s + 1`, and stores the
four positions. All twelve loads precede the four stores, so the thread
overwrites exactly its own input words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {ρ : SymRegs} {c g s p : ℕ} [Fact p.Prime]

/-- Instructions 216..337: the two layers of the pass of `log_stride = s` on
the group of thread `g`, from the addressing registers to the group increment. -/
theorem body (tab : Table p) (hk : Loaded P t) (arr : Tile (P.env t) c)
    (hρ : below 145 ρ = true) (hs : Ownership.Pass s) (hg : g < 256) :
    Body P t tab false c s g 216 338 (pass s g p ρ) ((164,u g)::control s g p ρ) := by
  intro x M N a m n h
  have r : Reached P t (reads c s g) M N a 216 (pass s g p ρ) := .start h
  have r := addresses hk hρ hs hg r
  have r := lanes01 hk arr hρ hs hg m r
  have r := tables2 hk hρ hs hg r
  have r := lanes23 hk arr hρ hs hg m r
  have r := tables0 hk hρ hs hg r
  have r := lanes02 hk arr hρ hs hg m r
  have r := tables1 hk hρ hs hg r
  obtain ⟨b,rd,hb⟩ := lanes13 hk arr hρ hs hg m r
  obtain ⟨d,wr,hd⟩ := stores (M := M) hk arr hs hg n hb
  obtain ⟨z,out,hz⟩ := (Reached.start (P := P) (t := t) (R := blank) (M := M) (N := N) hd).prune
    (κ := kept g p ρ) [(164,u g),(146,u 256),(147,u s),(148,flag s),(149,u (10-s))]
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)
  exact ⟨z,leaving (rd.publish wr) out,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
