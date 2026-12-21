import PE.ExpLUT.Practical.Reliability.CalendarPacketJobs
import PE.ExpLUT.Practical.Reliability.CalendarPhysicalRun

/-! All key slices are native callback reads, including the adaptive GPV routes and the five disjoint extension reservations. -/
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
open Call Scalar Scalar.LoopSpec IntegerTable
set_option maxRecDepth 3500
variable {r : ℕ} (h : Channel r) {j count start active : ℕ}

theorem extension (hj : j+count ≤ 699196) (ha : 0 < active)
    (hm : start+active ≤ count*32768) :
    let a := five r j count
    ∃ m, read h.service r ⟨.key,h.ids .key,a.area.first start active⟩ = .ok m ∧
      ∀ (i : Fin active) (next : ℕ → ℕ → ℕ),
      let idx : Fin (count*32768) := ⟨start+i.val,by omega⟩
      a.loop h.service h.ids r idx.val (readGaussian Cursor.spec accepted) next 640 m i.val 0 =
        some (Cursor.tryFive r (stage h.view .key) (Region.slotAt hj idx)).join := by
  obtain ⟨m,hread,_⟩ := five_loop h.reads hj ha hm ⟨0,ha⟩ (fun _ a => a)
  refine ⟨m,hread,fun i next => ?_⟩
  exact matching hread (fun n => (five r j count).loop h.service h.ids r (start+i.val)
    (readGaussian Cursor.spec accepted) next 640 n i.val 0) _ (five_loop h.reads hj ha hm i next)

theorem gpv (row : Fin 256) (t : Fin r) (v : Compact.R calendar)
    (hc : 0 < count) (hs : start+count ≤ Twin.lanes) :
    let base := columnBase r row t+Job.firstPart*384
    ∃ m, read h.service r ⟨.key,h.ids .key,(Gadget.region base).first start count⟩ = .ok m ∧
      ∀ (k : Fin count) (i : Twin.Lane), start+k.val = (Twin.rank i).val →
      ∀ next, Gadget.run h.service h.ids r base i v next 256 m k 0 0 =
        some (Twin.both (stage h.view .key) v base i) :=
  Gadget.starting h.reads (j:=columnBase r row t+Job.firstPart*384)
    (Region.column_ranges row t).2.2 v hc hs

theorem white (row : Fin 256) (t : Fin r) (hc : 0 < active)
    (hs : start+active ≤ Job.seedCount) :
    let base := columnBase r row t
    let a := ordinary .key base 3 Job.seedCount
    ∃ m, read h.service r ⟨.key,h.ids .key,a.area.first start active⟩ = .ok m ∧
      ∀ (i : Fin active) (next : ℕ → ℕ → ℕ),
      let tag := start+i.val
      a.loop h.service h.ids r tag (readGaussian (seedParams factors) some) next 128 m i.val 0 =
        some (PackedSampler.seedResult (Device.white (stage h.view .key) (fun _ => base)) 0 tag) := by
  obtain ⟨m,hr,he⟩ := h.gaussians (β:=ℤ) (s:=.key) (Region.column_ranges row t).1 hc hs
  refine ⟨m,hr,fun i next => ?_⟩
  let idx : Fin Job.seedCount := ⟨start+i.val,by omega⟩
  have hw := he i next (seedParams factors) Shape.white rfl some
  have hu : columnBase r row t+B ≤ (stage h.view .key).length := by
    rw [stage_length]; exact Region.column_limit row t
  have hw' := Device.word (stage h.view .key) (fun _ => columnBase r row t) 0 hu idx
  change Lookup.read _ _ (columnBase r row t+(start+i.val)*384) _ = _ at hw'
  rw [hw'] at hw
  have eq (v : Option ℤ) : v.bind some = v := by cases v <;> rfl
  rw [eq] at hw
  exact hw

#print axioms extension
#print axioms gpv
#print axioms white
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
