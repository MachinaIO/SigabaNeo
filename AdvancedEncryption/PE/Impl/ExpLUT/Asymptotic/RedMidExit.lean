import PE.Impl.ExpLUT.Asymptotic.RedMidPrepare
import PE.Impl.ExpLUT.Prog.RedKeyStorage
import PE.Impl.ExpLUT.Prog.RedKeyViewGlue

/-! Physical resource certificates for reloading the simulated public key and returning from the VM. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyM
open AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyC
open AdvancedEncryption.ExpLUT.Prog.KeyTime

theorem loadKey (M N K : ℕ) (x : Fin 64 → ℕ) (g : Fin 247 → ℕ)
    (ht : ∀ i, layout M N K x i ≤ M) (hg : ∀ i, g i ≤ M) (key : ℕ) (hk : g tMpk ≤ key) :
    Cert (.prog midLd14) (c3S (layout M N K x) g) (c3S (layout M N K (Function.update x 14 key)) g)
      (1*(2*(M+1)+5)) := by
  refine ⟨?_,(c1CX_bounds midLd14 (by simp [midLd14,c1CX]) _ _ (c3S_top ht hg)).2⟩
  change Prim.lenT (.copy (tRg 14) tMpk) _ ≤ _
  rw [c3_ld _ _ _ _ (by decide),←layout_update]
  apply c3S_mono _ le_rfl
  apply layout_mono
  intro i; simp only [Function.update_apply]; split_ifs <;> omega

def returned (M N K : ℕ) := c3S (layout M N K (fun _ => M)) (fun _ => M)

theorem returnVM (M N K : ℕ) (x : Fin 64 → ℕ) (g : Fin 247 → ℕ)
    (ht : ∀ i, layout M N K x i ≤ M) (hg : ∀ i, g i ≤ M) :
    Cert (.prog midFin) (c3S (layout M N K x) g) (returned M N K) (7*(2*(M+7)+5)) := by
  refine ⟨?_, (c1CX_bounds midFin (by simp [midFin,c1CX]) _ _ (c3S_top ht hg)).2⟩
  change Tape.Prog.lenBoundT midFin _ ≤ _
  simp only [midFin,Tape.Prog.lenBoundT]
  rw [c3_ld _ _ _ _ (by decide),c3_ld _ _ _ _ (by decide),c3_clr _ _ _ (by decide),
      c3_clr _ _ _ (by decide),c3_clr _ _ _ (by decide),c3_clr _ _ _ (by decide),c3_clr _ _ _ (by decide),
      ←layout_update,←layout_update]
  refine c3S_mono (layout_mono M N K ?_) ?_
  · intro i; simp only [Function.update_apply]; split_ifs <;>
      first | exact hg _ | simpa only [layout_register] using ht (tR i)
  · intro i; simp only [Function.update_apply]; split_ifs <;> first | exact Nat.zero_le _ | exact hg _

theorem returned_inputs (M N K : ℕ) (hn : N ≤ M) (hk : K ≤ M) (hr : N*K ≤ M) :
    RingInputs M N K (returned M N K ∘ rkE) := by
  rw [show returned M N K ∘ rkE = layout M N K (fun _ => M) from by
    funext j; exact c3S_lo (layout M N K (fun _ => M)) (fun _ => M) j]
  exact layout_inputs _ _ _ _ (fun _ => le_rfl) hr hn hk

theorem returned_bound (M N K : ℕ) (hn : N ≤ M) (hk : K ≤ M) (hr : N*K ≤ M) :
    ∀ i, returned M N K i ≤ M := c3S_top (layout_top _ _ _ _ (fun _ => le_rfl) hr hn hk) (fun _ => le_rfl)

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
