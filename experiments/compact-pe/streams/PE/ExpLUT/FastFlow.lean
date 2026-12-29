import PE.ExpLUT.RunStripeExecute
import PE.ExpLUT.FFTProduct

/-! # Composing scalar scans with certified batch operations -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

inductive Flow (D : Dims) (κ : ℕ) (p : Plan) : Env → Node → Bank D → Bank D → Prop
  | nil {e s} : Flow D κ p e (.seq []) s s
  | cons {e a ns s t u} (ha : Flow D κ p e a s t) (hb : Flow D κ p e (.seq ns) t u) :
      Flow D κ p e (.seq (a :: ns)) s u
  | loop {e i sz body n} {v : ℕ → Bank D} (hn : Size.eval κ e sz = n)
      (step : ∀ j < n, Flow D κ p (bindVar e i j) body (v j) (v (j+1))) :
      Flow D κ p e (.loop i sz body) (v 0) (v n)
  | base {e n s t} (r : Runs D κ p e n s t) : Flow D κ p e n s t
  | block {e n s t}
      (law : ∀ {S : ℕ} {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
        [LawfulFailure m] {H : Handler m}, BuffersOK S → H.coins 0 = pure [] →
        e "K" = D.K → Realizes S κ H p e n s t) : Flow D κ p e n s t

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

variable {i : String} {sz : Size} {body : Node} {n : ℕ}

theorem Flow.loop_inv {I : ℕ → Bank D → Prop}
    (hn : sz.eval κ e = n) (init : I 0 s)
    (step : ∀ j < n, ∀ v, I j v → ∃ w, Flow D κ p (bindVar e i j) body v w ∧ I (j+1) w) :
    ∃ g, Flow D κ p e (.loop i sz body) s g ∧ I n g := by
  suffices aux : ∀ k ≤ n, ∃ v : ℕ → Bank D, v 0 = s ∧ I k (v k) ∧
      ∀ j < k, Flow D κ p (bindVar e i j) body (v j) (v (j + 1)) by
    obtain ⟨v, h0, hi, hv⟩ := aux n le_rfl
    exact ⟨v n, h0 ▸ Flow.loop hn hv, hi⟩
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => s, rfl, init, by simp⟩
  | succ k ih =>
    obtain ⟨v, h0, hi, hv⟩ := ih (by omega)
    obtain ⟨w, hw, hw'⟩ := step k hk _ hi
    refine ⟨Function.update v (k+1) w, by simp [h0], by simpa using hw', ?_⟩
    intro j hj
    rw [Function.update_of_ne (by omega : j ≠ k + 1)]
    by_cases heq : j = k
    · subst j; simpa using hw
    · rw [Function.update_of_ne (by omega : j+1 ≠ k+1)]
      exact hv j (by omega)

variable {S : ℕ} {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
  [LawfulFailure m] {H : Handler m} {a : Node}

theorem lower (buf : BuffersOK S) (hc : H.coins 0 = pure [])
    (run : Flow D κ p e a s t) (hk : e "K" = D.K) (hw : keepsWidth a = true) :
    Realizes S κ H p e a s t := by
  induction run with
  | base z =>
    exact lower_runs copy_bank (binary_bank read_bank write_bank)
      (digit_bank read_bank write_bank) (select_bank read_bank write_bank) buf hc z hk hw
  | block law => exact law buf hc hk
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
      (I := fun j b => Stored p (v j) b ∧ Stripes.Frame a b) ⟨ha,fun _ _ => rfl⟩
      (fun j hj b ⟨hb,fb⟩ => by
        rw [hn] at hj
        have hkj : bindVar e i j "K" = D.K := by simp [bindVar,Ne.symm hw.1,hk]
        obtain ⟨c,rc,hc',fc⟩ := ih j hj hkj hw.2 b hb
        exact ⟨c,rc,hc',fb.trans fc⟩)
    rw [hn] at ex
    exact ex

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
