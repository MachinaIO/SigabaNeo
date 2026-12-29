import PE.ExpLUT.ReductionOracleSelMidDet
import PE.ExpLUT.RunEncMathRows

/-!
# The middle of `sel`: the view hypotheses

`ViewHyp`: the meaning `σ` after the samplers holds the instance, the reduction's own draws
`B⁽²⁾`, `H⁽²⁾`, `d₂`, the flooding errors `fl`, the programming bits `zr` and the constants, at the
positions of the layout. From `ViewHyp` and `DetFacts`, the final `mpk2` and `ct2` list the view
`view2 … (redPub …) … (redCore …)` (`ReductionOracleSelMidViewM`, `ReductionOracleSelMidViewC`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-- **The meaning after the samplers**, in terms of the view's ingredients. -/
structure ViewHyp (D : Dims) (κ : ℕ) (inst : CircInst (setting D) (Wb D) (Jh D))
    (B2 : BCol (Wb D) (setting D).τ → Rg D) (H2 : Jh D → Col (setting D).τ → Rg D) (d2 : Rg D)
    (fl : FloodV (setting D) (Pos κ)) (zr : PrI (setting D) (Pos κ) → Wb D → Bool)
    (σ : SB → ℕ → Rg D) : Prop where
  iaB : ∀ col : BCol (Wb D) D.K, σ .iaB (bIdx col) = inst.aB col
  ivB : ∀ col : BCol (Wb D) D.K, σ .ivB (bIdx col) = inst.vB col
  iad : σ .iad 0 = inst.ad
  ivd : σ .ivd 0 = inst.vd
  iaH : ∀ (j : Jh D) (col : Col D.K), σ .iaH (jIdx j * C2 D + colIdx col) = inst.aH j col
  ivH : ∀ (j : Jh D) (col : Col D.K), σ .ivH (jIdx j * C2 D + colIdx col) = inst.vH j col
  b2 : ∀ col : BCol (Wb D) D.K, σ .mpk2 (BC D + bIdx col) = B2 col
  h2 : ∀ (j : Jh D) (col : Col D.K), σ .hh2 (jIdx j * C2 D + colIdx col) = H2 j col
  d2 : σ .mpk2 (EncRun.od D κ + 1) = d2
  ea : ∀ (t : Fin D.b) (j ri col : Col D.K),
    σ .ct2 (EncRun.cca D + t * CD D + cdIdx j ri col) = fl.1 t (ri.1, j, ri.2) col
  ei : ∀ (t : Pos κ) (col : Col D.K), σ .ct2 (EncRun.ccb D + t * C2 D + colIdx col) = fl.2.1 t col
  ed : ∀ (t : Pos κ) (j ri col : Col D.K),
    σ .ct2 (EncRun.cci D κ + t * CD D + cdIdx j ri col) = fl.2.2.1 t (ri.1, j, ri.2) col
  e0 : ∀ col : Col D.K, σ .ct2 (EncRun.cc0 D κ + colIdx col) = fl.2.2.2 col
  z : ∀ (i : PrI (setting D) (Pos κ)) (w : Wb D),
    σ .Z2 ((prL D κ).idxOf i * D.mb + w) = bitVal (zr i w)
  e10 : σ .e10 0 = 1 ∧ σ .e10 1 = 0
  e01 : σ .e01 0 = 0 ∧ σ .e01 1 = 1
  g0 : ∀ col : Col D.K, σ .g0 (colIdx col) = (setting D).G 0 col
  g1 : ∀ col : Col D.K, σ .g1 (colIdx col) = (setting D).G 1 col

/-- The view of the reduction from its ingredients. -/
abbrev viewOf (D : Dims) (κ Sw : ℕ) (xb : ℕ → ℕ) (inst : CircInst (setting D) (Wb D) (Jh D))
    (B2 : BCol (Wb D) (setting D).τ → Rg D) (H2 : Jh D → Col (setting D).τ → Rg D) (d2 : Rg D)
    (fl : FloodV (setting D) (Pos κ)) (zr : PrI (setting D) (Pos κ) → Wb D → Bool) :
    MPKt D κ × CTt D κ :=
  view2 (helperMap D) Sw (redPub inst B2 H2 d2) (fun t => xb t) zr (redCore inst B2 H2 d2) fl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
