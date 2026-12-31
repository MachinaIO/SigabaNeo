import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardBodyFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardBodySecond

/-!
# The body of one group in a pass of `ntt_forward_kernel`

Instructions 345..466 of the decoded kernel, for thread `g` in the pass with
`log_stride = s`. The twelve loads at 361..456 read the four words of the group
and the staged multipliers with their Shoup words from the tile before the pass.
The four stores at 463..466 write the words of the group after both layers.
All loads precede the first store, so the group is updated in place.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {T : Type} {P : Machine T} {t : T} {c g s : ℕ}
  {ρ : SymRegs}

/-- 345..466: thread `g` replaces the four words of its group by their values
after the two layers of pass `s` and keeps the registers of the caller. -/
theorem body (tab : Table p) (hc : (P.env t).code = ntt_forward_kernel.body)
    (hw : (P.env t).window = 0) (arr : Tile (P.env t) c) (hρ : ∀ r ∈ ρ, r.1 < 246)
    (hs : Ownership.Pass s) (hg : g < 256) :
    Body P t tab true c s g 345 467 (atBody s g p ρ) (atExit s g p ρ) := by
  intro x M N a m n ha
  let y := tab.layer true (s+1) x
  let z := tab.layer true s y
  have n' : Resident tab true c z N := n
  have free : ∀ (W : WriteSet) (l : Loc), W l → ¬blank l := fun _ _ _ h => h
  obtain ⟨b,pre,hb⟩ := ((first (N := N) (y := y) hc hw arr hρ hs hg m rfl).seq
    (second (z := z) hc hw arr hρ hs hg m rfl)) a ha
  obtain ⟨d₀,w₀,h₀⟩ := store (R := blank) (M := M) hc hw (pc := 463) (r := 292) (b := 360)
    (σ := outRegs s g p z ++ ρ) (i := lane s g 0) (v := word s g z 0) rfl rfl rfl
    (n'.store arr hs hg (by decide)) b hb
  obtain ⟨d₁,w₁,h₁⟩ := store (R := blank) (M := M) hc hw (pc := 464) (r := 295) (b := 379)
    (i := lane s g 1) (v := word s g z 1) rfl rfl rfl (n'.store arr hs hg (by decide)) d₀ h₀
  obtain ⟨d₂,w₂,h₂⟩ := store (R := blank) (M := M) hc hw (pc := 465) (r := 298) (b := 385)
    (i := lane s g 2) (v := word s g z 2) rfl rfl rfl (n'.store arr hs hg (by decide)) d₁ h₁
  obtain ⟨d₃,w₃,h₃⟩ := store (R := blank) (M := M) hc hw (pc := 466) (r := 300) (b := 404)
    (i := lane s g 3) (v := word s g z 3) rfl rfl rfl (n'.store arr hs hg (by decide)) d₂ h₂
  refine ⟨d₃,pre.publish ?_,
    h₃.sub (keep hρ (X := outRegs s g p z) (Y := exitRegs s g p) rfl (by live))⟩
  exact w₀.append (w₁.append (w₂.append (w₃.append (.nil d₃) (free _)) (free _)) (free _))
    (free _)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
