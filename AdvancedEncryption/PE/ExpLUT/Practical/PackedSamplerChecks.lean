import PE.ExpLUT.Practical.PackedSampler.Ordered
import PE.ExpLUT.Practical.PackedSampler.LDLFlag
import PE.ExpLUT.Practical.PackedSampler.Stores

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-!
Calendar specialization. The spectral code uses 295 rows per lane,
while the outer Engine writes 256 successive anchors. All equality
claims below are source-level, with indexed CDT payloads provided by
the finite sampler and data transfers modeled by value.
-/

variable {ms : Master} {a : Active} {f : Factors} {words : List Bool}

/-- No arithmetic flag from a scheduled FFT, Apply, or inverse FFT
on the white rows actually returned by indexed sampling. An exhausted
white row has no reads by those kernels and no output write. -/
theorem batch_flags (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (w : Slice) (scratch : RowC) (rp c : ℕ) :
    let a := live w
    let x := whitePass w scratch
    Clear (fun i : Fin (c*W*N) => a (i.val/(W*N))=true →
      (transformActive false a c x i).valid ∧ (launchCenters ms rp a c x i).valid) ∧
    (∀ b<128, ∀ l<c, a l=true → Clear (fun i : Fin (tile*W) =>
      (resultTile ms rp (runTiles ms rp a c (transformActive false a c x) b) l (b*tile) i).valid)) :=
  launch_clean h ha (fun l _ hh => ⟨sampleRow w l,white_ready w scratch hh⟩) rp

theorem successful_lane (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (hl : l<c) (w rnd : Slice) (scratch : RowC) (initial : ℕ → ℤ)
    (hr : ready ms p c w rnd scratch l) :
    let out := fun u : Coordinate calendar =>
      download ms p c w rnd scratch initial (l*W*N+(FiniteSampler.coordinateOrder calendar u).val)
    let z := sampleRow w l
    (∀ u, |out u|<2^61) ∧
    (∀ u : Coordinate calendar,
      let i := (FiniteSampler.coordinateOrder calendar u).val
      let x := sampled ms p c w scratch (l*W*N+i)
      x.re.val=flatCenters 14 calendarBytes I calendarProfile z u ∧
      x.re.val=rawCenters 14 I calendarProfile z u ∧
      initPass x.re (loadQ calendarBytes.rounding) weightWords ∧
      FiniteSampler.sample (PackedRing.actual.rounding x.re.val) (rnd l i)=some (out u)) := by
  obtain ⟨hy,hb⟩ := downloaded h ha hl w rnd scratch initial hr
  refine ⟨hb,?_⟩
  intro u
  have hc := checked_lane h (calendar_checked_words I ha) hl hr.1 (white_ready w scratch hr.1) p
  dsimp only
  have he := hc.2.2.2 u
  have hi := coordinate_generic u
  have hu : (sampled ms p c w scratch (l*W*N+(FiniteSampler.coordinateOrder calendar u).val)).re.val =
      flatCenters 14 calendarBytes I calendarProfile (sampleRow w l) u := by
    rw [hi];exact he.1
  refine ⟨hu,?_,?_,?_⟩
  · rw [hi];exact he.2.1
  · rw [hi];exact he.2.2
  · rw [hu];exact hy u

/-- Entry point for the column tape proof. The lane mask and neighboring
memory are arbitrary, provided this lane is selected for the spectral
calculation. This equality of finite draws includes sampling failure. -/
theorem calendar_column (h : PackedRing.master f words=some I.T)
    (ha : Admitted calendarProfile I.T 21000) (hl : l<c) (hal : a l=true)
    (rp : ℕ) (scratch : RowC) (D : Tables calendar) :
    packedColumn (decoded f words) rp a c l scratch I D =
      rawColumn 14 I calendarProfile D :=
  engine_column (actual_master h) ha hl hal rp scratch D

theorem calendar_setup {pk : PK calendar} (h : FinitePE.setup calendar f words=some (pk,I.T))
    (ha : Admitted calendarProfile I.T 21000) (hl : l<c) (hal : a l=true)
    (rp : ℕ) (scratch : RowC) (bits : List Bool) :
    (packedColumn (decoded f words) rp a c l scratch I (loadedTables calendar_geometry)).read bits =
    (rawColumn 14 I calendarProfile PackedRing.actual).read bits :=
  tape_column (PackedRing.setup_master h) ha hl hal rp scratch bits

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
