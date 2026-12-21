import PE.ExpLUT.Practical.PackedSampler.Sweep

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- The unsigned count is the number of samples, as opposed to the
number of complex rows passed to FFT. -/
def launchCenters (ms : Master) (resident : ℕ) (a : Active) (c : ℕ) (x : RowC) :=
  let forward := transformActive false a c x
  let result := runTiles ms resident a c forward 128
  transformActive true a c result

def batch (ms : Master) (resident : ℕ) (a : Active) (c : ℕ) (xs : ℕ → Noise) :=
  launchCenters ms resident a c (whiteBuffer xs)

variable {ms : Master} {a : Active} {x : RowC} {z : Noise} {resident : ℕ}

theorem seed_fft (hx : Holds x l (whiteRows z)) (hl : l<c) (ha : a l=true) :
    Holds (transformActive false a c x) l (seedInput 14 calendarProfile z) :=
  transform_at false hl ha hx

theorem applied (h : MasterOf ms I) (hx : Holds x l (whiteRows z)) (hl : l<c) (ha : a l=true) :
    Holds (runTiles ms resident a c (transformActive false a c x) 128)
      l (slotRef I (seedInput 14 calendarProfile z)) :=
  tiles_eq h hl ha (seed_fft hx hl ha)

theorem output_eq (h : MasterOf ms I) (hx : Holds x l (whiteRows z)) (hl : l<c) (ha : a l=true) :
    Holds (launchCenters ms resident a c x) l
      (fun r j => flatOutput 14 calendarBytes I.T calendarProfile z (r,j)) :=
  transform_at true hl ha (applied h hx hl ha)

theorem batch_eq (h : MasterOf ms I) (xs : ℕ → Noise) (hl : l<c) (ha : a l=true)
    (u : Coordinate calendar) :
    batch ms resident a c xs (atCell l (rowId u.1) u.2) =
    flatOutput 14 calendarBytes I.T calendarProfile (xs l) u :=
  output_eq h (white_at xs l) hl ha u.1 u.2

theorem emitted (h : MasterOf ms I) (hc : Certificate I) (xs : ℕ → Noise) (hl : l<c)
    (ha : a l=true) (u : Coordinate calendar) :
    let center := batch ms resident a c xs (atCell l (rowId u.1) u.2)
    center.re.val = flatCenters 14 calendarBytes I calendarProfile (xs l) u ∧
    center.re.val = rawCenters 14 I calendarProfile (xs l) u ∧ center.valid ∧
    initPass center.re (loadQ calendarBytes.rounding) weightWords := by
  rw [batch_eq h xs hl ha]
  exact ⟨rfl,congrFun (congrFun hc.equality _) _,hc.outputValid _ _,(hc.init _ _).2⟩

theorem selected_independent (h : MasterOf ms I) (hx : Holds x l (whiteRows z))
    (hl : l<c) (ha : a l=true) {y : RowC} {b : Active} (hy : Holds y t (whiteRows z))
    (ht : t<n) (hb : b t=true) (resident' : ℕ) (r : RowId) (s : Coeff) :
    launchCenters ms resident a c x (atCell l (rowId r) s) =
      launchCenters ms resident' b n y (atCell t (rowId r) s) :=
  (output_eq h hx hl ha r s).trans (output_eq h hy ht hb r s).symm

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
