import PE.ExpLUT.Practical.PackedSampler.Serial
import PE.ExpLUT.Practical.PackedSampler.Download

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

structure TransformOrder (c : ℕ) where
  full : StreamOrder (c*W)
  one : ℕ → StreamOrder W

def orderedTransform (o : TransformOrder c) (inv : Bool) (a : Active) (x : RowC) :
    RowC := by
  classical
  exact fun i =>
    let l := laneAt i
    if l<c ∧ a l=true then
      if allLive a c then finish inv (livePass o.full inv x 15) i else
        finish inv (livePass (o.one l) inv (fun j => x (l*W*N+j)) 15) (i%(W*N))
    else x i

theorem transform_inside (o : TransformOrder c) (inv : Bool) (a : Active) (x : RowC)
    (hi : i<c*W*N) :
    orderedTransform o inv a x i=transformActive inv a c x i := by
  have hl : i/(W*N)<c := by unfold W N at *;omega
  simp only [orderedTransform,laneAt,transformActive,hl,true_and]
  split
  · split
    · exact ordered_fft _ _ _ hi
    · exact ordered_fft _ _ _ (Nat.mod_lt _ (by decide))
  · rfl

theorem ordered_at (o : TransformOrder c) (inv : Bool) {a : Active} {x : RowC}
    {f : Sample} (hl : l<c) (ha : a l=true) (hx : Holds x l f) :
    Holds (orderedTransform o inv a x) l (fun r => sequential 14 inv (f r)) := by
  intro r j
  rw [transform_inside o inv a x (cell_address hl (row_lt r) j.isLt).1]
  exact transform_at inv hl ha hx r j

/-- Top-level spectral computation with physical launch widths, any
legal FFT thread orders, and in-place per-lane Scatter. -/
def device (ms : Master) (rp : ℕ) (a : Active) (o v : TransformOrder c) (x : RowC) :=
  orderedTransform v true a (tileLoop ms rp a c (orderedTransform o false a x) 128)

variable {ms : Master} {a : Active}

theorem device_result (h : MasterOf ms I) (o v : TransformOrder c) (rp : ℕ)
    (hl : l<c) (hal : a l=true) {x : RowC} {z : Noise} (hx : Holds x l (whiteRows z)) :
    Holds (device ms rp a o v x) l
      (fun r j => flatOutput 14 calendarBytes I.T calendarProfile z (r,j)) := by
  have hf : Holds (orderedTransform o false a x) l (seedInput 14 calendarProfile z) :=
    ordered_at o false hl hal hx
  rw [device,sweep_eq h _ _ _ _ le_rfl]
  exact ordered_at v true hl hal (tiles_eq h hl hal hf)

theorem device_center (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (o v : TransformOrder c) (rp : ℕ) (w : Slice) (scratch : RowC) (hl : l<c)
    (hal : live w l=true) (u : Coordinate calendar) :
    let j := (FiniteSampler.coordinateOrder calendar u).val
    let y := device ms rp (live w) o v (whitePass w scratch) (l*W*N+j)
    y.re.val = flatCenters 14 calendarBytes I calendarProfile (sampleRow w l) u ∧
    y.re.val = rawCenters 14 I calendarProfile (sampleRow w l) u ∧
    y.valid ∧ initPass y.re (loadQ calendarBytes.rounding) weightWords := by
  have hc := calendar_checked_words I ha
  have he := device_result h o v rp hl hal (white_ready w scratch hal)
  dsimp only
  erw [coordinate_index,← Nat.add_assoc,← atCell,he u.1 u.2]
  exact ⟨rfl,congrFun (congrFun hc.equality _) _,hc.outputValid _ _,(hc.init _ _).2⟩

def deviceScheme (ms : Master) (rp : ℕ) (a : Active) (o v : TransformOrder c)
    (l : ℕ) (scratch : RowC) (I : Input calendar) : Scheme calendar :=
  { rawScheme 14 I calendarProfile with
    transform := fun z u => (device ms rp a o v (withLane scratch l z)
      (l*W*N+(FiniteSampler.coordinateOrder calendar u).val)).re.val }

theorem device_scheme (h : MasterOf ms I) (o v : TransformOrder c) (rp : ℕ)
    (hl : l<c) (hal : a l=true) (scratch : RowC) :
    deviceScheme ms rp a o v l scratch I = packedScheme ms rp a c l scratch I := by
  rw [scheme_eq h hl hal]
  have he : (fun (z : Noise) (u : Coordinate calendar) =>
      (device ms rp a o v (withLane scratch l z)
        (l*W*N+(FiniteSampler.coordinateOrder calendar u).val)).re.val) =
      flatCenters 14 calendarBytes I calendarProfile := by
    funext z u
    erw [coordinate_index,← Nat.add_assoc,← atCell,
      device_result h o v rp hl hal (inserted scratch l z) u.1 u.2];rfl
  exact congrArg (fun f : Noise → Coordinate calendar → ℤ =>
    ({ rawScheme 14 I calendarProfile with transform := f } : Scheme calendar)) he

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
