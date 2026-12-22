import PE.ExpLUT.Practical.Reliability.CalendarKeyPackets

/-! Replay the physical rounding refill loop on an actual packed inverse-transform limb of an admitted active lane. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus.Channel
open Call Scalar Scalar.LoopSpec IntegerTable PackedSampler FastWords FastTransform
set_option maxRecDepth 3800
variable {r c t start active : ℕ} (h : Channel r)
    {ms : Master} {I : Input calendar} (s : Device.Launch c) (j : Device.Starts)

/-- For each surviving lane the rounding scalar is driven by the output
of its actual ordered transform. Every lane reuses the same initial tile. -/
theorem rounding (hm : MasterOf ms I) (ha : Source.Admitted calendarProfile I.T 21000)
    (ht : t < c) (row : Fin 256) (rep : Fin r) (he : j t = columnBase r row rep)
    (hc : 0 < active) (hs : start+active ≤ Job.seedCount)
    (hw : live (Device.white (stage h.view .key) j) t = true) :
    let l := stage h.view .key
    let base := j t + Job.seedCount*384
    let a := ordinary .key base 3 Job.seedCount
    ∃ m, read h.service r ⟨.key,h.ids .key,a.area.first start active⟩ = .ok m ∧
      ∀ (k : Fin active) (u : Coordinate calendar),
        start+k.val = (FiniteSampler.coordinateOrder calendar u).val →
        ∀ (next : ℕ → ℕ → ℕ),
        let idx := start+k.val
        let y := Device.values ms s l j (t*W*N+idx)
        let A := roundParams calendarProfile weightWords y.re.val
        a.loop h.service h.ids r idx (readGaussian A some) next 128 m k.val 0 =
          some (roundingPass ms s.resident c (Device.white l j)
            (Device.noise l j) s.scratch t idx) := by
  let l := stage h.view .key
  have hd : (Region.triple (j t+Job.seedCount*384) Job.seedCount).Fits (limit r .key) := by
    rw [he];exact (Region.column_ranges row rep).2.1
  obtain ⟨m,hr,hg⟩ := h.gaussians (s:=.key) (β:=ℤ) hd hc hs
  refine ⟨m,hr,fun k u hu next => ?_⟩
  have hl : j t+B ≤ l.length := by
    rw [he,stage_length];exact Region.column_limit row rep
  let w := Device.white l j
  let z := sampleRow w t
  have hi := Shape.calendar_rounding I ha z u
  rw [← calendar_centers I ha] at hi
  have hv := hg k next _ hi rfl some
  have eq (v : Option ℤ) : v.bind some = v := by cases v <;> rfl
  have hx := (device_center hm ha s.forward s.inverse s.resident w s.scratch ht hw u).1
  rw [eq,hu] at hv
  dsimp only
  rw [hu,Device.values,hx,weights_loaded.2,
    round_replay hm ht _ _ _ _ u,Device.one l j ha hl hw]
  exact hv

#print axioms rounding
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
