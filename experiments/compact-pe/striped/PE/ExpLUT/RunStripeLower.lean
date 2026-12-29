import PE.ExpLUT.RunStripeLowerSpec

/-!
# A bank execution gives an actual execution

The width variable stays in scope across all the local loops. For a zero
iteration count no handler is invoked. Each nonempty loop carries the bank
representation and its frame as a joint invariant.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

mutual
def keepsWidth : Node → Bool
  | .loop i _ b => i != "K" && keepsWidth b
  | .seq ns => keepsWidthAll ns
  | _ => true
def keepsWidthAll : List Node → Bool
  | [] => true
  | n :: ns => keepsWidth n && keepsWidthAll ns
end

theorem point_width : keepsWidth Slots.point = true := by decide +kernel

variable {D : Dims} {κ S : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m} {n : Node}

theorem Frame.trans {a b c : Store} (h : Frame a b) (h' : Frame b c) : Frame a c :=
  fun x hx => (h' x hx).trans (h x hx)

theorem lower_runs (copy : CopySpec) (binary : BinarySpec) (digit : DigitSpec)
    (sel : SelectSpec) (buf : BuffersOK S) (hc : H.coins 0 = pure [])
    (run : Runs D κ p e n s t) (hk : e "K" = D.K) (hw : keepsWidth n = true) :
    Realizes S κ H p e n s t := by
  induction run with
  | nil =>
    intro a ha
    exact ⟨a,by rw [Node.run_seq,Node.runAll_nil,LawfulFailure.pure_eq],ha,fun _ _ => rfl⟩
  | cons _ _ ih ih' =>
    change (_ && _) = true at hw
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp hw
    intro a ha
    obtain ⟨b,rb,hb,fb⟩ := ih hk h1 a ha
    obtain ⟨c,rc,hc',fc⟩ := ih' hk h2 b hb
    rw [Node.run_seq] at rc
    refine ⟨c,?_,hc',fb.trans fc⟩
    rw [Node.run_seq,Node.runAll_cons,rb,LawfulFailure.pure_eq,pure_bind,rc]
  | @loop e i sz body k v hn _ ih =>
    change ((i != "K") && keepsWidth body) = true at hw
    simp only [Bool.and_eq_true,bne_iff_ne] at hw
    intro a ha
    have ex := ex_loop (S := S) (H := H) (κ := κ) (i := i) (sz := sz)
      (body := body) (env := e) (s := a)
      (I := fun j b => Stored p (v j) b ∧ Frame a b) ⟨ha,fun _ _ => rfl⟩
      (fun j hj b ⟨hb,fb⟩ => by
        rw [hn] at hj
        have hkj : bindVar e i j "K" = D.K := by simp [bindVar,Ne.symm hw.1,hk]
        obtain ⟨c,rc,hc',fc⟩ := ih j hj hkj hw.2 b hb
        exact ⟨c,rc,hc',fb.trans fc⟩)
    rw [hn] at ex
    exact ex
  | copy hn hz hx => exact copy buf hk hn hz hx
  | sel hz ht hx hy => exact sel buf hk hz ht hx hy
  | add _ hz hx hy => exact binary buf hc hk hz hx hy (altGood_add D) trivial
  | sub _ hz hx hy => exact binary buf hc hk hz hx hy (altGood_sub D) trivial
  | times _ hz hx hy h => exact binary buf hc hk hz hx hy (altGood_short D) h
  | half _ hz hx => exact binary buf hc hk hz hx hx (logUnits_good D).2 trivial
  | bit _ hz hx => exact digit buf hc hk hz hx

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
