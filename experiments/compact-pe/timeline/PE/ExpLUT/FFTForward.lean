import PE.ExpLUT.FFTProduct

/-! # The end of a forward tier -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

variable {op : Node}

def NegationSpec (D : Dims) (κ : ℕ) (p : Plan) (r R v : ℕ) (op : Node) :=
  ∀ {e : Env} {s : Bank D} {g : Shape} {x : Mem D}, Bounds D p e r R v →
    2^R ≤ span p → 3 ≤ g.e → g.e+3 ≤ R → s "U" 0 = 1 →
    s "mid" 0 = ↑(FlatPass.cols g) → s "period" 0 = ↑(rows g) →
    Has (s "X") 0 (2^R) x → ∀ (c : Plane) (y : Mem D),
      ∃ t, Runs D κ p e op s t ∧ Stable s t ∧ t "outside" = s "outside" ∧
        Has (t "X") 0 (2^R) (PostRanges.negate R g c y x)

theorem forward_ok (neg : NegationSpec D κ p r R v op) :
    EndSpec D κ p r R v false (closeForward op) := by
  intro e s g x h alloc hg hd hu word hx c y
  obtain ⟨a,ra,fa,wa⟩ := WordButterfly.decode_shape (κ := κ) h hu word hd
  obtain ⟨b,rb,fb,kb,xb⟩ := neg h alloc hg hd (by rw [fa _ (by decide),hu]) wa.cols wa.rows
    (x := x) (by rw [fa _ (by decide)]; exact hx) c y
  have f := (Stable.of_frame fa).trans fb
  have mb : WordLayout.Marked b g :=
    ⟨by rw [f.unit,hu],by rw [f.degree,word]⟩
  obtain ⟨t,rt,ft,xt⟩ := WordLayout.shrink_run (κ := κ) h alloc hg hd mb xb
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),f.trans (Stable.of_frame ft),
    by rw [ft _ (by decide),kb,fa _ (by decide)],xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
