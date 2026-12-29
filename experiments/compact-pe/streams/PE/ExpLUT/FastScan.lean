import PE.ExpLUT.FastRoute
import PE.ExpLUT.FastPlane

/-! # Compositional rules for pointwise word and predicate scans -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}


open StableRoute (flag)
open Sweep (LaneOp)
variable {F : ℕ} {b z a c : String} {f u : ℕ → Bool}

abbrev Bit (x : Mem D) (F : ℕ) (f : ℕ → Bool) := Has x 0 F (BitPlanes.mask D f)

theorem mask_zero (D : Dims) (f : ℕ → Bool) (i : ℕ) :
    BitPlanes.mask D f i = 0 ↔ f i = false := by
  constructor
  · intro hz
    have h := BitPlanes.canonical D f i
    rw [hz,ZMod.val_zero] at h
    cases he : f i <;> simp_all
  · intro hz
    simp [BitPlanes.mask,hz]

theorem at_zero {x y : Mem D} (h : Has x 0 F y) {i : ℕ} (hi : i < F) : x i = y i := by
  simpa using h i hi

theorem has_zero {x y : Mem D} (h : ∀ i < F, x i = y i) : Has x 0 F y :=
  fun i hi => by rw [zero_add,h i hi]

theorem entire (x : Mem D) (F : ℕ) : Has x 0 F x := has_zero fun _ _ => rfl

theorem scan (h : Sweep.Room D p e F) (z : String) (op : LaneOp) (s : Bank D) (κ : ℕ)
    (hz : z ∈ localNames := by decide) (hu : z ≠ "U" := by decide)
    (ok : ∀ b ∈ op.sources, b ∈ localNames := by simp [LaneOp.sources,localNames]) :
    ∃ t, Flow D κ p e (scanTo z op) s t ∧ Preserves s t [z] ∧
      ∀ i < F, t z i = op.val κ e s i := by
  exact ⟨_,.base (Sweep.scan_run op h hz hu ok),writes_frame _ _,fun _ hi => writes_before _ hi⟩

theorem pick (h : Sweep.Room D p e F) (z c a b : String)
    (hc : Bit (s c) F f) (ha : Has (s a) 0 F x) (hb : Has (s b) 0 F y)
    (hz : z ∈ localNames := by decide) (hu : z ≠ "U" := by decide)
    (h₀ : c ∈ localNames := by decide) (h₁ : a ∈ localNames := by decide)
    (h₂ : b ∈ localNames := by decide) :
    ∃ t, Flow D κ p e (scanTo z (.choose c a b)) s t ∧ Preserves s t [z] ∧
      Has (t z) 0 F (fun i => if f i then x i else y i) := by
  obtain ⟨t,r',g',v'⟩ := scan h z (.choose c a b) s κ hz hu (by simp [LaneOp.sources,h₀,h₁,h₂])
  refine ⟨t,r',g',has_zero fun i hi => ?_⟩
  rw [v' i hi,LaneOp.val,at_zero hc hi,at_zero ha hi,at_zero hb hi]
  simp only [mask_zero]
  cases f i <;> simp

def mark (z a : String) (rev : Bool) : Node := .seq [
  scanTo z (.add a a),
  scanTo z (if rev then .sub z "ones" else .sub "ones" z)]

def signed (rev : Bool) (f : ℕ → Bool) := if rev then StreamRoute.other f else f

theorem mark_run (h : Sweep.Room D p e F) (z a : String) (rev : Bool)
    (ho : Units s F) (ha : Bit (s a) F f)
    (hz : z ∈ localNames := by decide) (hu : z ≠ "U" := by decide)
    (hn : z ≠ "ones" := by decide) (ok : a ∈ localNames := by decide) :
    ∃ t, Flow D κ p e (mark z a rev) s t ∧ Preserves s t [z] ∧
      Flags (t z) F (signed rev f) := by
  obtain ⟨w,rw',fw,vw⟩ := scan h z (.add a a) s κ hz hu (by simp [LaneOp.sources,ok])
  obtain ⟨t,rt,ft,vt⟩ := scan h z (if rev then .sub z "ones" else .sub "ones" z) w κ hz hu
    (by cases rev <;> simp [LaneOp.sources,hz,show "ones" ∈ localNames by decide])
  have hw : w "ones" = s "ones" := fw _ (by simp [Ne.symm hn])
  refine ⟨t,.cons rw' (.cons rt .nil),fw.again ft,has_zero fun i hi => ?_⟩
  rw [vt i hi]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,LaneOp.val,vw i hi,hw,
    at_zero ho hi,at_zero ha hi,signed,StreamRoute.other,flag,BitPlanes.mask]
    <;> cases f i <;> simp

def units : Node := scanTo "ones" .unit

theorem units_run (h : Sweep.Room D p e F) (hu : s "U" 0 = 1) :
    ∃ t, Flow D κ p e units s t ∧ Preserves s t ["ones"] ∧ Units t F := by
  obtain ⟨t,rt,ft,vt⟩ := scan h "ones" .unit s κ
  exact ⟨t,rt,ft,has_zero fun i hi => (vt i hi).trans hu⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
