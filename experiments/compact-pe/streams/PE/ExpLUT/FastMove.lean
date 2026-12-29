import PE.ExpLUT.FastScan

/-! # One pass for a stable move and two passes for a shuffle -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}


open StreamRoute (other)
variable {F : ℕ} {z a f u : String} {b c : ℕ → Bool}

def move (z f u a : String) (rev : Bool) : Node := .seq [
  mark "J" f rev,mark "V" u rev,route z "J" "V" a]

def safe (a : String) : Prop := a ∈ localNames ∧ a ≠ "J" ∧ a ≠ "V" ∧ a ≠ "L"

instance (a : String) : Decidable (safe a) := by unfold safe; infer_instance

theorem move_run (h : Sweep.Room D p e F) (nz : 0 < F) (z f u a : String) (rev : Bool)
    (ho : Units s F) (hf : Bit (s f) F b) (hg : Bit (s u) F c) (hx : Has (s a) 0 F x)
    (hz : z ∈ localNames := by decide) (h₁ : safe f := by decide)
    (h₂ : safe u := by decide) (h₃ : safe a := by decide) :
    ∃ t, Flow D κ p e (move z f u a rev) s t ∧ Preserves s t ["J","V",z] ∧
      Has (t z) 0 F (StreamRoute.route 0 F (signed rev b) (signed rev c) x) := by
  obtain ⟨v,rv,fv,av⟩ := mark_run (κ := κ) h "J" f rev ho hf (ok := h₁.1)
  have ov : Units v F := by unfold Units; rw [fv _ (by decide)]; exact ho
  have gv : Bit (v u) F c := by rw [fv _ (by simp [h₂.2.1])]; exact hg
  obtain ⟨w,rw',fw,aw⟩ := mark_run (κ := κ) h "V" u rev ov gv (ok := h₂.1)
  have ow : Units w F := by unfold Units; rw [fw _ (by decide)]; exact ov
  have bw : Flags (w "J") F (signed rev b) := by rw [fw _ (by decide)]; exact av
  have xw : Has (w a) 0 F x := by
    rw [fw _ (by simp [h₃.2.2.1]),fv _ (by simp [h₃.2.1])]; exact hx
  have rt := route_run (κ := κ) h nz hz (by decide) (by decide) h₃.1 ow bw aw xw
  exact ⟨_,.cons rv (.cons rw' (.cons rt .nil)),(fv.chain fw).chain (writes_frame _ _),
    has_zero fun _ hi => writes_before _ hi⟩

def shuffle (z f u a : String) : Node := .seq [
  move "L" f u a false,move z f u a true,scanTo z (.add "L" z)]

theorem shuffle_run (h : Sweep.Room D p e F) (nz : 0 < F) (z f u a : String)
    (ho : Units s F) (hf : Bit (s f) F b) (hg : Bit (s u) F c) (hx : Has (s a) 0 F x)
    (hz : safe z := by decide) (hu : z ≠ "U" := by decide)
    (h₁ : safe f := by decide) (h₂ : safe u := by decide) (h₃ : safe a := by decide) :
    ∃ t, Flow D κ p e (shuffle z f u a) s t ∧ Preserves s t ["J","V","L",z] ∧
      Has (t z) 0 F (StreamRoute.weave 0 F b c x) := by
  obtain ⟨v,rv,fv,av⟩ := move_run (κ := κ) h nz "L" f u a false ho hf hg hx
    (by decide) h₁ h₂ h₃
  have ov : Units v F := by unfold Units; rw [fv _ (by decide)]; exact ho
  have get : ∀ j, safe j → v j = s j := fun j hj => fv _ (by
    simp [hj.2.1,hj.2.2.1,hj.2.2.2])
  obtain ⟨w,rw',fw,aw⟩ := move_run (κ := κ) h nz z f u a true ov
    (b := b) (by rw [get _ h₁]; exact hf) (c := c) (by rw [get _ h₂]; exact hg)
    (x := x) (by rw [get _ h₃]; exact hx) hz.1 h₁ h₂ h₃
  obtain ⟨t,rt,ft,at'⟩ := scan h z (.add "L" z) w κ hz.1 hu
    (by simp [Sweep.LaneOp.sources,hz.1,show "L" ∈ localNames by decide])
  refine ⟨t,.cons rv (.cons rw' (.cons rt .nil)),
    ((fv.chain fw).chain ft).more (by simp),has_zero fun i hi => ?_⟩
  rw [at' i hi,Sweep.LaneOp.val,fw _ (by simp [Ne.symm hz.2.2.2]),
    at_zero av hi,at_zero aw hi]
  cases hci : c i <;> simp [StreamRoute.weave,signed,StreamRoute.route,other,hci]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
