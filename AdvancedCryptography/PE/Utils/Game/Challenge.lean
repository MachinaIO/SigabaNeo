import PE.Utils.Game.Generic

/-!
# The challenge of the experiment: drawn early, or changed once

The challenge is answered at most once. Two consequences for the experiment `Generic.oracle`:

* **Eager challenge** (`runWith_eager_chal`): a challenger whose answer to the challenge `μ` is
  `f σ c μ` for a fresh `c ← cl σ` runs, observably, the same experiment as the challenger that
  draws `c` together with its secret at the selection (`eagerSpec`) and answers `f σ c μ`. After the
  challenge `c` is never read again (`runWith_answered`), before it the two draws commute with every
  other answer.
* **A statistical change of the challenge** (`closeTo_runWith_chal`): if the law of the challenge
  moves by at most `ε` for every secret and message, the experiment moves by at most `ε`, once.
-/

namespace AdvancedCryptography.PE.Generic

open SigabaNeo Cslib Cslib.Probability
open scoped ENNReal

variable {U : Universe} {Sig C : Type}

/-! ### After the challenge -/

/-- The challenge was answered: the attribute and the secret are set. -/
def Answered (s : GState U Sig) : Prop := s.msg.isSome ∧ s.attr.isSome ∧ s.sec.isSome

/-- Answers of two challengers with the same public key, key answers and flag, and different
challenges, on a state after the challenge. -/
theorem oracle_answered (sp sp' : Spec U Sig) (hkey : sp'.key = sp.key)
    (hauth : sp'.auth = sp.auth) (q : Fin 3 × List Bool) (s : GState U Sig) (hs : Answered s) :
    oracle sp' q s = oracle sp q s := by
  rcases s with ⟨attr, sec, msg, bad⟩
  obtain ⟨hm, ha, hσ⟩ := hs
  obtain ⟨μ, rfl⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp hσ
  simp [oracle, oracleWith, hkey, hauth]

theorem answered_preserve (sp : Spec U Sig) (q : Fin 3 × List Bool) (s : GState U Sig)
    (hs : Answered s) (a : List Bool) (s' : GState U Sig) (h : (a, s') ∈ (oracle sp q s).support) :
    Answered s' := by
  rcases s with ⟨attr, sec, msg, bad⟩
  obtain ⟨hm, ha, hσ⟩ := hs
  obtain ⟨μ, rfl⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp hσ
  by_cases hq : q.1 = selectOp
  · simp only [oracle, oracleWith, hq, ite_true, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rw [h.2]; exact ⟨rfl, rfl, rfl⟩
  · have hk := oracleWith_keep sp q hq _ (a, s') h
    by_cases hk' : q.1 = keyGenOp
    · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_left hk', PMF.mem_support_map_iff] at h
      obtain ⟨sk, -, he⟩ := h
      cases he; exact ⟨rfl, rfl, rfl⟩
    · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk', PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h
      rw [h.2]; exact ⟨rfl, rfl, rfl⟩

/-- **After the challenge** two challengers that differ only in their challenge run alike. -/
theorem runWith_answered {α : Type} (sp sp' : Spec U Sig) (hkey : sp'.key = sp.key) (hauth : sp'.auth = sp.auth)
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) (s : GState U Sig)
    (hs : Answered s) :
    ProbOracleComp.runWith (oracle sp') program s = ProbOracleComp.runWith (oracle sp) program s := by
  have h := ProbOracleComp.runWith_map_state_of_invariant (oracle sp') (oracle sp) id Answered
    (fun q s hs a s' h => answered_preserve sp' q s hs a s' h)
    (fun q s hs => by rw [oracle_answered sp sp' hkey hauth q s hs]; exact PMF.map_id _)
    program s hs
  rw [show (fun x : α × GState U Sig => match x with | (a, s') => (a, id s')) = id from
    funext fun _ => rfl, PMF.map_id] at h
  exact h

/-! ### A statistical change of the challenge -/

/-- **A statistical change of the challenge costs its distance once.** -/
theorem closeTo_runWith_chal {α : Type} (sp sp' : Spec U Sig) (hsetup : sp'.setup = sp.setup)
    (hpub : sp'.pub = sp.pub) (hkey : sp'.key = sp.key) (hauth : sp'.auth = sp.auth) {ε : ℝ≥0∞}
    (h : ∀ σ μ, CloseTo (sp.chal σ μ) (sp'.chal σ μ) ε)
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) :
    ∀ s : GState U Sig, CloseTo (ProbOracleComp.runWith (oracle sp) program s)
      (ProbOracleComp.runWith (oracle sp') program s) ε := by
  induction program using ProbOracleComp.induction with
  | pure a => intro s; simpa using (CloseTo.refl (PMF.pure (a, s))).mono (zero_le (a := ε))
  | sample_bind n cont ih =>
    intro s
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
    exact CloseTo.bind_right _ fun i _ => ih i s
  | query_bind q cont ih =>
    intro s
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    by_cases hq : q.1 = selectOp
    · have e : oracle sp' q s = oracle sp q s := by
        simp only [oracle, oracleWith, ite_eq_left hq, hsetup, hpub]
      rw [e]; exact CloseTo.bind_right _ fun r _ => ih r.1 r.2
    by_cases hk : q.1 = keyGenOp
    · have e : oracle sp' q s = oracle sp q s := by
        simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_left hk, hkey, hauth]
      rw [e]; exact CloseTo.bind_right _ fun r _ => ih r.1 r.2
    rcases s with ⟨attr, sec, msg, bad⟩
    rcases attr with _ | x
    · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk, PMF.pure_bind]; exact ih _ _
    rcases sec with _ | σ
    · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk, PMF.pure_bind]; exact ih _ _
    rcases msg with _ | μ₀
    · rcases hd : decode U.encMsg q.2 with _ | μ
      · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk, hd, PMF.pure_bind]; exact ih _ _
      · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk, hd, PMF.bind_map]
        have e := (h σ μ).bind (g := fun ct => ProbOracleComp.runWith (oracle sp') (cont ct)
            { attr := some x, sec := some σ, msg := some μ, bad := bad })
          (f := fun ct => ProbOracleComp.runWith (oracle sp) (cont ct)
            { attr := some x, sec := some σ, msg := some μ, bad := bad }) (δ := 0)
          fun ct _ => by
            rw [runWith_answered sp sp' hkey hauth _ _ ⟨rfl, rfl, rfl⟩]
            exact CloseTo.refl _
        rw [add_zero] at e
        exact e
    · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_right hk, PMF.pure_bind]; exact ih _ _

/-! ### Eager challenge -/

variable (sp : Spec U Sig) (cl : Sig → PMF C) (f : Sig → C → U.Msg → List Bool)

/-- The challenger drawing the coins `c ← cl σ` of the challenge with the secret `σ`. -/
noncomputable def eagerSpec : Spec U (Sig × C) where
  setup x := (sp.setup x).bind fun σ => (cl σ).map (σ, ·)
  pub σc := sp.pub σc.1
  key σc := sp.key σc.1
  chal σc μ := PMF.pure (f σc.1 σc.2 μ)
  auth := sp.auth

/-- The eager state with the coins `c`. -/
def liftSec (s : GState U Sig) (c : C) : GState U (Sig × C) :=
  { attr := s.attr, sec := s.sec.map (·, c), msg := s.msg, bad := s.bad }

/-- The law of the eager state given the lazy one: fresh coins of the secret. -/
noncomputable def eagerLaw (s : GState U Sig) : PMF (GState U (Sig × C)) :=
  match s.sec with
  | some σ => (cl σ).map (liftSec s)
  | none => PMF.pure { attr := s.attr, sec := none, msg := s.msg, bad := s.bad }

theorem mapSec_liftSec (s : GState U Sig) (c : C) : mapSec Prod.fst (liftSec s c) = s := by
  rcases s with ⟨attr, sec, msg, bad⟩
  rcases sec with _ | σ <;> rfl

/-- After the challenge the eager challenger is the lazy one with its coins forgotten. -/
theorem runWith_answered_fst {α : Type}
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) (s : GState U (Sig × C))
    (hs : Answered s) :
    (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) program s).map
        (fun r => (r.1, mapSec Prod.fst r.2)) =
      ProbOracleComp.runWith (oracle sp) program (mapSec Prod.fst s) := by
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ _ Answered
    (fun q s hs a s' h => answered_preserve _ q s hs a s' h) (fun q s hs => ?_) program s hs
  rcases s with ⟨attr, sec, msg, bad⟩
  obtain ⟨hm, ha, hσ⟩ := hs
  obtain ⟨μ, rfl⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp hσ
  by_cases hq : q.1 = selectOp
  · simp [oracle, oracleWith, hq, mapSec]
  by_cases hk : q.1 = keyGenOp
  · simp only [oracle, oracleWith, ite_eq_right hq, ite_eq_left hk, mapSec, eagerSpec, PMF.map_comp]
    rfl
  · simp [oracle, oracleWith, hq, hk, mapSec]

/-- After the challenge the coins drawn with the secret are never read. -/
theorem eager_bind_obs_answered {α : Type}
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) (s : GState U Sig)
    (hs : Answered s) :
    (eagerLaw cl s).bind (fun s' =>
        (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) program s').map obs) =
      (ProbOracleComp.runWith (oracle sp) program s).map obs := by
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs.2.2
  have hc : ∀ c, (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) program
      (liftSec s c)).map obs = (ProbOracleComp.runWith (oracle sp) program s).map obs := by
    intro c
    have hA : Answered (liftSec s c) := ⟨hs.1, hs.2.1, by simp [liftSec, hσ]⟩
    have := runWith_answered_fst sp cl f program (liftSec s c) hA
    rw [mapSec_liftSec] at this
    rw [← this, PMF.map_comp]
    rfl
  simp only [eagerLaw, hσ, PMF.bind_map, Function.comp_def, hc]
  exact PMF.bind_const _ _

/-- Before the challenge, drawing the coins with the secret commutes with every answer other
than the challenge. -/
theorem eager_comm (q : Fin 3 × List Bool) (s : GState U Sig) (hI : s.sec.isSome = s.attr.isSome)
    (hmsg : s.msg = none)
    (hq : q.1 = selectOp ∨ q.1 = keyGenOp ∨ s.sec = none ∨ decode U.encMsg q.2 = none) :
    (eagerLaw cl s).bind (oracle (eagerSpec sp cl f) q) =
      (oracle sp q s).bind fun r => (eagerLaw cl r.2).map (r.1, ·) := by
  rcases s with ⟨attr, sec, msg, bad⟩
  simp only at hI hmsg hq
  subst hmsg
  by_cases hs : q.1 = selectOp
  · rcases attr with _ | x
    · rcases sec with _ | σ
      · rcases hd : decode U.encAttr q.2 with _ | x
        · simp [eagerLaw, oracle, oracleWith, hs, hd]
        · simp only [eagerLaw, oracle, oracleWith, ite_eq_left hs, hd, PMF.pure_bind, eagerSpec,
            PMF.bind_map, PMF.map_bind, PMF.map_comp]
          refine congrArg (PMF.bind _) (funext fun σ => ?_)
          simp only [Function.comp_def, PMF.map]
          rw [PMF.bind_bind]
          simp only [PMF.pure_bind]
          rfl
      · exact absurd hI (by simp)
    · rcases sec with _ | σ
      · exact absurd hI (by simp)
      · simp only [eagerLaw, oracle, oracleWith, ite_eq_left hs, PMF.bind_map, PMF.pure_bind,
          Function.comp_def]
        rw [PMF.map_comp]
        rfl
  by_cases hk : q.1 = keyGenOp
  · rcases attr with _ | x <;> rcases sec with _ | σ
    · simp only [eagerLaw, oracle, oracleWith, ite_eq_right hs, ite_eq_left hk, PMF.pure_bind, PMF.pure_map]
    · exact absurd hI (by simp)
    · exact absurd hI (by simp)
    · simp only [eagerLaw, oracle, oracleWith, ite_eq_right hs, ite_eq_left hk, PMF.bind_map,
        Function.comp_def, eagerSpec, PMF.map_comp]
      simp only [PMF.map]
      simp only [Function.comp_def]
      rw [PMF.bind_comm]
      rfl
  · rcases attr with _ | x <;> rcases sec with _ | σ
    · simp only [eagerLaw, oracle, oracleWith, ite_eq_right hs, ite_eq_right hk, PMF.pure_bind, PMF.pure_map]
    · exact absurd hI (by simp)
    · exact absurd hI (by simp)
    · have hd : decode U.encMsg q.2 = none := by
        rcases hq with h | h | h | h
        · exact absurd h hs
        · exact absurd h hk
        · cases h
        · exact h
      simp only [eagerLaw, oracle, oracleWith, ite_eq_right hs, ite_eq_right hk, hd, PMF.bind_map,
        PMF.pure_bind, Function.comp_def]
      rw [PMF.map_comp]
      rfl

theorem inv_preserve (q : Fin 3 × List Bool) (s : GState U Sig)
    (hI : s.sec.isSome = s.attr.isSome) (hM : s.msg.isSome → s.attr.isSome)
    (r : List Bool × GState U Sig) (hr : r ∈ (oracle sp q s).support) :
    r.2.sec.isSome = r.2.attr.isSome ∧ (r.2.msg.isSome → r.2.attr.isSome) := by
  rcases s with ⟨attr, sec, msg, bad⟩
  by_cases hs : q.1 = selectOp
  · rcases attr with _ | x
    · rcases hd : decode U.encAttr q.2 with _ | x
      · simp only [oracle, oracleWith, ite_eq_left hs, hd, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨hI, hM⟩
      · simp only [oracle, oracleWith, ite_eq_left hs, hd, PMF.mem_support_map_iff] at hr
        obtain ⟨σ, -, rfl⟩ := hr
        exact ⟨rfl, fun _ => rfl⟩
    · simp only [oracle, oracleWith, ite_eq_left hs, PMF.mem_support_pure_iff] at hr
      subst hr; exact ⟨hI, hM⟩
  · have hk := oracleWith_keep sp q hs _ r hr
    refine ⟨by rw [hk.1, hk.2]; exact hI, fun hm => ?_⟩
    rw [hk.1]
    by_cases hk' : q.1 = keyGenOp
    · simp only [oracle, oracleWith, ite_eq_right hs, ite_eq_left hk'] at hr
      split at hr
      · simp only [PMF.mem_support_map_iff] at hr
        obtain ⟨sk, -, rfl⟩ := hr
        exact hM hm
      · simp only [PMF.mem_support_pure_iff] at hr
        subst hr; exact hM hm
    · simp only [oracle, oracleWith, ite_eq_right hs, ite_eq_right hk'] at hr
      split at hr
      · rfl
      · simp only [PMF.mem_support_pure_iff] at hr
        subst hr; exact hM hm

/-- **Eager challenge, from any state**: the lazy experiment seen through `obs` is the eager one
from fresh coins of the secret. -/
theorem eager_obs {α : Type} (hchal : ∀ σ μ, sp.chal σ μ = (cl σ).map (f σ · μ))
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) :
    ∀ s : GState U Sig, s.sec.isSome = s.attr.isSome → (s.msg.isSome → s.attr.isSome) →
      (eagerLaw cl s).bind (fun s' =>
          (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) program s').map obs) =
        (ProbOracleComp.runWith (oracle sp) program s).map obs := by
  induction program using ProbOracleComp.induction with
  | pure a =>
    intro s hI hM
    rcases s with ⟨attr, sec, msg, bad⟩
    rcases sec with _ | σ
    · simp [eagerLaw, obs]
    · simp only [eagerLaw, PMF.bind_map, ProbOracleComp.runWith_pure, PMF.pure_map,
        Function.comp_def]
      show (cl σ).bind (fun _ => PMF.pure (obs (a, ⟨attr, some σ, msg, bad⟩))) = _
      exact PMF.bind_const _ _
  | sample_bind n cont ih =>
    intro s hI hM
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind, Function.comp_def]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun i => ih i s hI hM)
  | query_bind q cont ih =>
    intro s hI hM
    cases hmsg : s.msg with
    | some μ₀ =>
      have hm : s.msg.isSome := by rw [hmsg]; rfl
      exact eager_bind_obs_answered sp cl f _ s ⟨hm, hM hm, hI ▸ hM hm⟩
    | none =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      by_cases hq : q.1 = selectOp ∨ q.1 = keyGenOp ∨ s.sec = none ∨ decode U.encMsg q.2 = none
      · rw [← PMF.bind_bind, eager_comm sp cl f q s hI hmsg hq, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        rw [PMF.bind_map]
        exact ih r.1 r.2 (inv_preserve sp q s hI hM r hr).1 (inv_preserve sp q s hI hM r hr).2
      · simp only [not_or] at hq
        obtain ⟨hs, hk, hσ, hd⟩ := hq
        obtain ⟨σ, hσ'⟩ := Option.ne_none_iff_exists'.mp hσ
        obtain ⟨μ, hd'⟩ := Option.ne_none_iff_exists'.mp hd
        rcases s with ⟨attr, sec, msg, bad⟩
        simp only at hσ' hmsg hI
        subst hσ' hmsg
        rcases attr with _ | x
        · exact absurd hI (by simp)
        simp only [eagerLaw, PMF.bind_map, Function.comp_def, oracle, oracleWith, ite_eq_right hs,
          ite_eq_right hk, hd', liftSec, Option.map_some, eagerSpec, PMF.pure_bind, hchal, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun c => ?_)
        have hA : Answered ({ attr := some x, sec := some (σ, c), msg := some μ, bad := bad } :
          GState U (Sig × C)) := ⟨rfl, rfl, rfl⟩
        have := runWith_answered_fst sp cl f (cont (f σ c μ)) _ hA
        show PMF.map obs (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) (cont (f σ c μ))
            { attr := some x, sec := some (σ, c), msg := some μ, bad := bad }) =
          PMF.map obs (ProbOracleComp.runWith (oracle sp) (cont (f σ c μ))
            { attr := some x, sec := some σ, msg := some μ, bad := bad })
        rw [show ({ attr := some x, sec := some σ, msg := some μ, bad := bad } : GState U Sig) =
          mapSec Prod.fst ({ attr := some x, sec := some (σ, c), msg := some μ, bad := bad } :
            GState U (Sig × C)) from rfl, ← this, PMF.map_comp]
        rfl

/-- **Eager challenge**: the experiment of a challenger answering the challenge with fresh coins
is, observably, the experiment of the challenger drawing them with its secret. -/
theorem runWith_eager_chal {α : Type} (hchal : ∀ σ μ, sp.chal σ μ = (cl σ).map (f σ · μ))
    (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) :
    (ProbOracleComp.runWith (oracle sp) program ({} : GState U Sig)).map obs =
      (ProbOracleComp.runWith (oracle (eagerSpec sp cl f)) program
        ({} : GState U (Sig × C))).map obs := by
  rw [← eager_obs sp cl f hchal program {} rfl (by simp)]
  simp only [eagerLaw, PMF.pure_bind]

end AdvancedCryptography.PE.Generic
