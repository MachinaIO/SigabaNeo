import PE.ExpLUT.Practical.PackedSampler.Gadget
import PE.ExpLUT.Practical.PackedSampler.Queue
import PE.ExpLUT.Practical.PackedSampler.Success

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (actual master Rounded encodeAnchor complete)
variable {ms : Master} {x : RowC} {a : Active} {v : ℕ → ℤ}

theorem coordinate_generic {param : Params} (u : Coordinate param) :
    (FiniteSampler.coordinateOrder param u).val =
    (SpectralSampler.index u.1 u.2).val := rfl

theorem coordinate_index (u : Coordinate calendar) :
    (FiniteSampler.coordinateOrder calendar u).val = rowId u.1*N+u.2.val :=
  (coordinate_generic u).trans (index_eq u.1 u.2)

theorem sample_ok {T : BlockSampler.Table} {w : List Bool} {z : ℤ}
    (h : FiniteSampler.sample T w=some z) : some z ∈ (BlockSampler.draw T).support := by
  rw [← h];exact PackedRing.tape_retry T 128 w

theorem seed_input (w : ℕ → List Bool)
    (hv : ∀ i<W*N, FiniteSampler.sample actual.seed (w i) = some (v i))
    (hw : ∀ i<W*N, x (l*W*N+i)=whiteWord (v i)) :
    Holds x l (whiteRows (seedsOf v)) := by
  refine indexed_white (v:=v) ?_ hw
  intro i hi
  exact sample_ok (hv i hi)

def readCenter (ms : Master) (rp : ℕ) (a : Active) (count : ℕ) (x : RowC) (l : ℕ)
    (u : Coordinate calendar) :=
  (launchCenters ms rp a count x (l*W*N+(SpectralSampler.index u.1 u.2).val)).re.val

theorem indexed_lane (ha : Admitted calendarProfile I.T 21000) (h : MasterOf ms I)
    (hl : l<c) (hal : a l=true) (rp : ℕ) (w : ℕ → List Bool)
    (hv : ∀ i<W*N, FiniteSampler.sample actual.seed (w i) = some (v i))
    (hw : ∀ i<W*N, x (l*W*N+i)=whiteWord (v i)) :
    successLane ms rp a c x l (seedsOf v) I ∧
    readCenter ms rp a c x l = flatCenters 14 calendarBytes I calendarProfile (seedsOf v) := by
  have hh := checked_lane h (calendar_checked_words I ha) hl hal (seed_input w hv hw) rp
  exact ⟨hh,funext fun u => (hh.2.2.2 u).1⟩

/-- The rounding payload and all the downstream GPV blocks can be
replayed verbatim, including the case where sampling returns none. -/
theorem replay (h : MasterOf ms I) (hl : l<c) (hal : a l=true) (rp : ℕ)
    {z : Noise} (hx : Holds x l (whiteRows z)) (words : Coordinate calendar → List Bool) :
    (fun u => FiniteSampler.sample (actual.rounding (readCenter ms rp a c x l u)) (words u)) =
    fun u => FiniteSampler.sample
      (actual.rounding (flatCenters 14 calendarBytes I calendarProfile z u)) (words u) := by
  funext u
  erw [readCenter,index_eq u.1 u.2,← Nat.add_assoc,← atCell]
  erw [output_eq (resident:=rp) h hx hl hal u.1 u.2];rfl

theorem pair_reached {y : Compact.R calendar} {S : Draws calendar} {tape : List Bool}
    (hs : (FiniteSampler.steps actual y (GPV.schedule calendar) ⟨0,0⟩).read tape = some S)
    (q : Tower calendar) (j : Fin calendar.n) :
    ∃ D t a, PairReady y q j D ∧ Drew calendar_geometry y (q,j,PackedRing.zeroPlace) D t ∧
    Drew calendar_geometry y (q,j,PackedRing.onePlace) (GPV.write (q,j,PackedRing.zeroPlace) D t) a ∧
    lastWord (updateWord (startWord y q j t) PackedRing.onePlace a) =
      finishDigit y S q PackedRing.zeroPlace j ∧ a = finishDigit y S q PackedRing.onePlace j ∧
    ∀ i, |finishDigit y S q i j| ≤ 1000000 := by
  obtain ⟨D,t,a,h₀,ht,ha,he⟩ := PackedRing.tape_reached hs q j
  have hp := pair_ready h₀ y
  obtain ⟨h₁,h₂⟩ := (hp.2.2 t ht).2 a ha
  exact ⟨D,t,a,hp,ht,ha,h₁.2.2.1.trans (he _).symm,(he _ |>.trans h₂).symm,
    PackedRing.lift_reached (PackedRing.tape_reached hs) q j⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
