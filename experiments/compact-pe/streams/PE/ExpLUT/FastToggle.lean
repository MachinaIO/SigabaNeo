import PE.ExpLUT.FastMove

/-! # A dynamic exchange and the two broadcast classes -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}


open StreamRoute (mask)
open Sweep (LaneOp)
variable {f : ℕ → Bool} {i : ℕ}

def exchange : Node := .seq [
  FastPlane.node,
  scanTo "Dg" (.sub "ones" "H"),
  shuffle "A" "Dg" "H" "X"]

def exchangeChanges := ["B","Q","H","Dg","J","V","L","A"]

def mate (d : ℕ) (x : Mem D) : Mem D := fun i => x (i ^^^ 2^d)

theorem mask_true (d : ℕ) : mask d true = fun i => i.testBit d := by
  funext i; simp [mask]

theorem exchange_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1) (ho : Units s (2^R))
    (word : s "mid" 0 = ↑d) (hd : d < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Flow D κ p e exchange s t ∧ Preserves s t exchangeChanges ∧
      Bit (t "H") (2^R) (mask d true) ∧ Has (t "A") 0 (2^R) (mate d x) := by
  obtain ⟨a,ra,qa⟩ := FastPlane.runs_full (κ := κ) h hu word hd.le
  have oa : Units a (2^R) := by unfold Units; rw [qa.frame _ (by decide)]; exact ho
  have ha : Bit (a "H") (2^R) (mask d true) := by rw [mask_true]; exact qa.data
  obtain ⟨b,rb,fb,vb⟩ := scan h.toRoom "Dg" (.sub "ones" "H") a κ
  have ob : Units b (2^R) := by unfold Units; rw [fb _ (by decide)]; exact oa
  have hb : Bit (b "H") (2^R) (mask d true) := by rw [fb _ (by decide)]; exact ha
  have xb : Has (b "X") 0 (2^R) x := by
    rw [fb _ (by decide),qa.frame _ (by decide)]; exact hx
  have db : Bit (b "Dg") (2^R) (mask d false) := by
    apply has_zero
    intro i hi
    rw [vb i hi,Sweep.LaneOp.val,at_zero oa hi,at_zero ha hi]
    cases hbit : i.testBit d <;> simp [BitPlanes.mask,mask,hbit]
  obtain ⟨t,rt,ft,xt⟩ := shuffle_run (κ := κ) h.toRoom (Nat.two_pow_pos _) "A" "Dg" "H" "X"
    ob db hb xb
  refine ⟨t,.cons (.base ra) (.cons rb (.cons rt .nil)),(qa.frame.chain fb).chain ft,
    by rw [ft _ (by decide)]; exact hb,has_zero fun i hi => ?_⟩
  exact (at_zero xt hi).trans (StreamRoute.weave_toggle 0 x hd hi true)

def gated : Node := .seq [exchange,scanTo "X" (.choose "target" "A" "X")]

def gatedChanges := exchangeChanges ++ ["X"]

theorem gated_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1) (ho : Units s (2^R))
    (word : s "mid" 0 = ↑d) (hd : d < R) (hf : Bit (s "target") (2^R) f)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Flow D κ p e gated s t ∧ Preserves s t gatedChanges ∧
      Bit (t "H") (2^R) (mask d true) ∧
      Has (t "X") 0 (2^R) (FlatPass.switch (2^R) d f x) := by
  obtain ⟨a,ra,fa,ha,xa⟩ := exchange_run (κ := κ) h hu ho word hd hx
  have ta : Bit (a "target") (2^R) f := by rw [fa _ (by decide)]; exact hf
  have ya : Has (a "X") 0 (2^R) x := by rw [fa _ (by decide)]; exact hx
  obtain ⟨t,rt,ft,xt⟩ := pick (κ := κ) h.toRoom "X" "target" "A" "X" ta xa ya
  refine ⟨t,.cons ra (.cons rt .nil),fa.chain ft,by rw [ft _ (by decide)]; exact ha,
    has_zero fun i hi => ?_⟩
  rw [at_zero xt hi,StreamRoute.switch_eq 0 x hd hi f]
  have eq := StreamRoute.weave_toggle 0 x hd hi true
  rw [Bool.not_true] at eq
  rw [eq]
  rfl

def classes : Node := .seq [
  exchange,scanTo "Z" (.choose "H" "A" "X"),scanTo "X" (.choose "H" "X" "A")]

theorem fan_eq (x : Mem D) (hd : d < R) (hi : i < 2^R) (b : Bool) :
    StreamRoute.fan 0 (2^R) d b x i =
      if mask d b i then x i else mate d x i := by
  rw [StreamRoute.fan]
  split
  · rfl
  · rename_i hi'
    have hh : mask d (!b) i = true := by
      rw [← StreamRoute.other_mask]; simp [StreamRoute.other,hi']
    simpa [mate] using StreamRoute.route_toggle 0 x hd hi hh

theorem classes_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1) (ho : Units s (2^R))
    (word : s "mid" 0 = ↑d) (hd : d < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Flow D κ p e classes s t ∧ Preserves s t (exchangeChanges ++ ["Z","X"]) ∧
      Has (t "Z") 0 (2^R) (StreamRoute.fan 0 (2^R) d false x) ∧
      Has (t "X") 0 (2^R) (StreamRoute.fan 0 (2^R) d true x) := by
  obtain ⟨a,ra,fa,ha,xa⟩ := exchange_run (κ := κ) h hu ho word hd hx
  have ya : Has (a "X") 0 (2^R) x := by rw [fa _ (by decide)]; exact hx
  obtain ⟨b,rb,fb,zb⟩ := pick (κ := κ) h.toRoom "Z" "H" "A" "X" ha xa ya
  have hb : Bit (b "H") (2^R) (mask d true) := by rw [fb _ (by decide)]; exact ha
  have yb : Has (b "X") 0 (2^R) x := by rw [fb _ (by decide)]; exact ya
  have ab : Has (b "A") 0 (2^R) (mate d x) := by rw [fb _ (by decide)]; exact xa
  obtain ⟨t,rt,ft,xt⟩ := pick (κ := κ) h.toRoom "X" "H" "X" "A" hb yb ab
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),fa.chain (fb.chain ft),?_,?_⟩
  · rw [ft _ (by decide)]
    apply has_zero
    intro i hi
    rw [at_zero zb hi,fan_eq x hd hi]
    cases hh : i.testBit d <;> simp [mask,hh]
  · exact has_zero fun i hi => (at_zero xt hi).trans (fan_eq x hd hi true).symm

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
