import PE.ExpLUT.FFTRelease
import PE.ExpLUT.WordFold
import PE.ExpLUT.WordClose

/-! # The last inverse butterfly and exact prefix packing -/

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

theorem splitWords_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = ↑g.e) (hd : g.e+3 ≤ R) :
    ∃ t, Runs D κ p e splitWords s t ∧ Preserves s t ["mid","period","block"] ∧
      t "mid" 0 = ↑(FlatFold.mu g) ∧ t "period" 0 = ↑g.p.l := by
  obtain ⟨a,ra,fa,wa⟩ := WordButterfly.decode_shape (κ := κ) h hu word hd
  have mid := wa.cols
  have top := wa.total
  rw [(WordAxis.equalities g).2] at top
  simp only [(WordAxis.equalities g).1,Nat.cast_add,Nat.cast_ofNat] at mid
  obtain ⟨b,rb,fb,lo⟩ := WordAxis.start_run (κ := κ) .low h
    (by rw [fa _ (by decide),hu]) (by rw [fa _ (by decide),word]) mid top
  let t := put b "period" 0 (b "period" 0 - b "U" 0)
  have rt : Runs D κ p e (sub (ptr "period") (ptr "period") (ptr "U")) b t :=
    Runs.sub h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have ft : Preserves b t ["period"] := put_frame _ _ _ _
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),((fa.chain fb).chain ft).more (by simp),
    by rw [ft _ (by decide)]; exact lo,?_⟩
  simp [t,put,fb "period" (by decide),fb "U" (by decide),fa "U" (by decide),hu,wa.rows,rows]

theorem reverse_ok : EndSpec D κ p r R v true closeReverse := by
  intro e s g x h alloc hg hd hu word hx c y
  obtain ⟨a,ra,fa,ca,pa⟩ := splitWords_run (κ := κ) h hu word hd
  have ua : a "U" 0 = 1 := by rw [fa _ (by decide),hu]
  obtain ⟨b,rb,fb,xb⟩ := WordFold.runs (κ := κ) hg hd h alloc ua ca pa
    (x := x) (by rw [fa _ (by decide)]; exact hx)
  obtain ⟨t,rt,ft,xt,_⟩ := WordClose.runs_packed (κ := κ) (s := b) g hg hd h alloc
    (by rw [fb _ (by decide),ua]) (by rw [fb _ (by decide),ca]) (by rw [fb _ (by decide),pa]) xb
  have fr := (fa.chain fb).chain ft
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),Stable.of_frame fr,fr _ (by decide),xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
