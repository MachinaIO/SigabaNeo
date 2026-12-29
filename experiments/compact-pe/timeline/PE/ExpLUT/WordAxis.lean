import PE.ExpLUT.WordButterfly
import PE.ExpLUT.WordWire
import PE.ExpLUT.WordMirror

/-! # Endpoints for the two changes of physical layout -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordAxis
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open FlatPack (mu)
open Timeline (mux mux_run)

def lower (g : Shape) : Start → ℕ
  | .low => mu g
  | .flag => mu g + 1
  | .pitch => mu g + 2
  | .next => mu g + 3
  | .exponent => g.e
  | .grid => g.e + 3

def upper (R : ℕ) (g : Shape) : Stop → ℕ
  | .endGrid => g.e+3
  | .endArena => R

theorem equalities (g : Shape) :
    FlatPass.cols g = mu g + 2 ∧ FlatPass.cols g + rows g = g.e + 3 := by
  refine ⟨?_,by rw [add_comm,FlatPass.bits]⟩
  unfold FlatPass.cols CoeffFFT.nextExp
  change _ = g.e - g.e/2 + 2
  omega

theorem start_run (l : Start) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (word : s "spread" 0 = ↑g.e)
    (mid : s "mid" 0 = (↑(mu g) : ZMod D.q)+2) (top : s "block" 0 = ↑(g.e+3)) :
    ∃ t, Runs D κ p e (start l) s t ∧ Preserves s t ["mid"] ∧
      t "mid" 0 = ↑(lower g l) := by
  have fm : FitsRef D κ p e (ptr "mid") := local_fits (by decide)
  have fu : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  let a := put s "mid" 0 (s "mid" 0 - s "U" 0)
  have ra : Runs D κ p e (sub (ptr "mid") (ptr "mid") (ptr "U")) s a :=
    Runs.sub h.k fm fm fu
  have fa : Preserves s a ["mid"] := put_frame _ _ _ _
  cases l with
  | low =>
    let t := put a "mid" 0 (a "mid" 0 - a "U" 0)
    have rt : Runs D κ p e (sub (ptr "mid") (ptr "mid") (ptr "U")) a t :=
      Runs.sub h.k fm fm fu
    refine ⟨t,.cons ra (.cons rt .nil),fa.again (put_frame _ _ _ _),?_⟩
    simp [t,a,put,hu,mid,lower]
    ring
  | flag =>
    refine ⟨a,ra,fa,?_⟩
    simp [a,put,hu,mid,lower]
    ring
  | pitch =>
    exact ⟨s,.nil,fun _ _ => rfl,by simp [lower,mid]⟩
  | next =>
    let t := put s "mid" 0 (s "mid" 0 + s "U" 0)
    refine ⟨t,Runs.add h.k fm fm fu,put_frame _ _ _ _,?_⟩
    simp [t,put,hu,mid,lower]
    ring
  | exponent =>
    let t := put s "mid" 0 (s "spread" 0)
    refine ⟨t,?_,put_frame _ _ _ _,by simp [t,put,word,lower]⟩
    exact Runs.copy_one (s := s) fm (x := ptr "spread") (local_fits (by decide))
  | grid =>
    let t := put s "mid" 0 (s "block" 0)
    refine ⟨t,?_,put_frame _ _ _ _,by simp [t,put,top,lower]⟩
    exact Runs.copy_one (s := s) fm (x := ptr "block") (local_fits (by decide))

theorem stop_run (u : Stop) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (top : s "block" 0 = ↑(g.e+3)) :
    ∃ t, Runs D κ p e (stop u) s t ∧ Preserves s t ["period"] ∧
      t "period" 0 = ↑(upper R g u) := by
  cases u with
  | endGrid =>
    let t := put s "period" 0 (s "block" 0)
    refine ⟨t,?_,put_frame _ _ _ _,by simp [t,put,top,upper]⟩
    exact Runs.copy_one (s := s) (local_fits (b := "period") (by decide))
      (x := ptr "block") (local_fits (by decide))
  | endArena =>
    let t := put s "period" 0 (↑R)
    refine ⟨t,?_,put_frame _ _ _ _,by simp [t,put,upper]⟩
    exact constant_run h.k hu (by decide) (by decide) h.address

theorem position_run (l : Start) (u : Stop) (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = ↑g.e) (hd : g.e+3 ≤ R) :
    ∃ t, Runs D κ p e (position l u) s t ∧ Preserves s t ["mid","period","block"] ∧
      t "mid" 0 = ↑(lower g l) ∧ t "period" 0 = ↑(upper R g u) := by
  obtain ⟨a,ra,fa,wa⟩ := WordButterfly.decode_shape (κ := κ) h hu word hd
  have mid := wa.cols
  have top := wa.total
  rw [(equalities g).2] at top
  simp only [(equalities g).1,Nat.cast_add,Nat.cast_ofNat] at mid
  obtain ⟨b,rb,fb,lo⟩ := start_run (κ := κ) l h
    (by rw [fa _ (by decide),hu]) (by rw [fa _ (by decide),word]) mid top
  obtain ⟨t,rt,ft,hi⟩ := stop_run (κ := κ) (g := g) (s := b) u h
    (by rw [fb _ (by decide),fa _ (by decide),hu]) (by rw [fb _ (by decide),top])
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),((fa.chain fb).chain ft).more (by simp),
    by rw [ft _ (by decide),lo],hi⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordAxis
