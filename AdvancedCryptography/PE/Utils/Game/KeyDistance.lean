import PE.Utils.Game.Mask
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# A statistical change of the key answers

Two challengers with the same setup, public key, challenge and authorization whose answers to a
key query are within `ε` run experiments within `n ε`, where `n` bounds the key queries of the
adversary on every path (`KeyBounded`, a budget in the sense of
`Cslib.OracleComp.IsCostBounded`; every query bound is one, `KeyBounded.of_isQueryBounded`).

The answers need to be close only where the experiment can read them:

* `closeTo_runWith_key_selected`: from a state with a selected attribute, for the secrets related
  to that attribute by an arbitrary relation `R`;
* `closeTo_runWith_key_good`: from any state, when the setup draws a secret outside `R` with
  probability at most `δ` (a bad event of the setup): `n ε + δ`;
* `closeTo_runWith_key`: for the secrets in the support of the setup: `n ε`;
* `closeTo_runWith_key_mask`: for the secrets in the support of the setup and the queries that are
  not authorized for the selected attribute, between the masked challengers (`Spec.mask`), which
  answer an authorized query with the empty word;
* `closeTo_runWith_key_common`, `closeTo_runWith_key_mask_common`: two challengers whose key
  answers are both close to a common ideal law.

The bounds are adaptive: the adversary chooses each query from the previous answers, and the
induction is over its program.

For the run of a circuit program `A` the number of key queries is at most `A.cost`, hence at most
`A.costWith c` for every charge `c` (`keyBounded_runOracle`, `keyBounded_runOracle_costWith`).
-/

namespace AdvancedCryptography.PE.Generic

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Circuit Cslib Cslib.Probability
open scoped ENNReal

variable {U : Universe} {Sig : Type}

/-- The cost of a call of the adversary: one for a key query, nothing for a private sample, the
selection or the challenge. -/
def keyCost : ℕ ⊕ (Fin 3 × List Bool) → ℕ :=
  Sum.elim (fun _ => 0) fun q => if q.1 = keyGenOp then 1 else 0

/-- The program makes at most `n` key queries on every path, whatever the answers. -/
abbrev KeyBounded {α : Type} (program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    (n : ℕ) : Prop :=
  OracleComp.IsCostBounded keyCost program n

/-- A bound on all the queries bounds the key queries. -/
theorem KeyBounded.of_isQueryBounded {α : Type}
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (h : program.IsQueryBounded n) : KeyBounded program n :=
  OracleComp.IsCostBounded.of_le h fun q => by
    rcases q with k | q
    · exact le_rfl
    · simp only [keyCost, Sum.elim_inr]; split_ifs <;> omega

theorem KeyBounded.mono {α : Type}
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n m : ℕ}
    (h : KeyBounded program n) (hnm : n ≤ m) : KeyBounded program m :=
  OracleComp.IsCostBounded.mono h hnm

/-! ### After the selection -/

section Selected

variable (sp sp' : Spec U Sig) (hchal : sp'.chal = sp.chal) (hauth : sp'.auth = sp.auth)
  {ε : ℝ≥0∞} (R : U.Attr → Sig → Prop)
  (hkey : ∀ x σ, R x σ → ∀ C, CloseTo (sp.key σ C) (sp'.key σ C) ε)

include hchal hauth hkey in
/-- **Key answers within `ε`, after the selection**: from a state whose attribute is selected and
whose secret is related to it by `R`, the experiments are within `n ε` for `n` key queries. The
setup and the public key are not read any more. -/
theorem closeTo_runWith_key_selected {α : Type}
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    ∀ s : GState U Sig, s.attr.isSome → (∀ x σ, s.attr = some x → s.sec = some σ → R x σ) →
      CloseTo (ProbOracleComp.runWith (oracle sp) program s)
        (ProbOracleComp.runWith (oracle sp') program s) (n * ε) := by
  induction hq with
  | pure a n =>
    intro s _ _
    change CloseTo (ProbOracleComp.runWith (oracle sp) (pure a) s)
      (ProbOracleComp.runWith (oracle sp') (pure a) s) _
    simp only [ProbOracleComp.runWith_pure]
    exact (CloseTo.refl _).mono bot_le
  | liftBind q cont n _ ih =>
    intro s hs hR
    have hne : ¬ (keyGenOp : Fin 3) = selectOp := by decide
    have hmono : (n : ℝ≥0∞) * ε ≤ ((n + keyCost q : ℕ) : ℝ≥0∞) * ε := by
      gcongr; exact Nat.le_add_right _ _
    rcases q with k | q
    · rw [← ProbOracleComp.sample_unifFin]
      simp only [ProbOracleComp.runWith_sample_bind]
      exact (CloseTo.bind_right _ fun i _ => ih i s hs hR).mono hmono
    · change CloseTo (ProbOracleComp.runWith (oracle sp) (ProbOracleComp.query q >>= cont) s)
        (ProbOracleComp.runWith (oracle sp') (ProbOracleComp.query q >>= cont) s) _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rcases s with ⟨attr, sec, msg, bad⟩
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hs
      by_cases hsel : q.1 = selectOp
      · simp only [oracle, oracleWith, hsel, ↓reduceIte, PMF.pure_bind]
        exact (ih [] _ hs hR).mono hmono
      by_cases hk : q.1 = keyGenOp
      · rcases sec with _ | σ
        · simp only [oracle, oracleWith, hk, hne, ↓reduceIte, PMF.pure_bind]
          exact (ih [] _ hs hR).mono hmono
        · simp only [oracle, oracleWith, hk, hne, ↓reduceIte, hauth]
          set s₁ : GState U Sig :=
            ⟨some x, some σ, msg, bad || sp.auth q.2 x⟩ with hs₁
          have e := ((hkey x σ (hR x σ rfl rfl) q.2).map fun sk => (sk, s₁)).bind
            (f := fun r => ProbOracleComp.runWith (oracle sp) (cont r.1) r.2)
            (g := fun r => ProbOracleComp.runWith (oracle sp') (cont r.1) r.2)
            (δ := n * ε) fun r hr => by
              obtain ⟨sk, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
              exact ih sk _ rfl fun x' σ' hx' hσ' => hR x' σ' hx' hσ'
          refine e.mono (le_of_eq ?_)
          simp only [keyCost, Sum.elim_inr, hk, ↓reduceIte]
          push_cast
          ring
      · have e : oracle sp' q { attr := some x, sec := sec, msg := msg, bad := bad } =
            oracle sp q { attr := some x, sec := sec, msg := msg, bad := bad } := by
          simp only [oracle, oracleWith, hsel, hk, ↓reduceIte, hchal]
        rw [e]
        refine (CloseTo.bind_right _ fun r hr => ih r.1 r.2 ?_ ?_).mono hmono
        · rw [(oracleWith_keep sp q hsel _ r hr).1]; rfl
        · intro x' σ' hx' hσ'
          rw [(oracleWith_keep sp q hsel _ r hr).1] at hx'
          rw [(oracleWith_keep sp q hsel _ r hr).2] at hσ'
          exact hR x' σ' hx' hσ'

end Selected

/-! ### From any state -/

section General

variable (sp sp' : Spec U Sig) (hsetup : sp'.setup = sp.setup) (hpub : sp'.pub = sp.pub)
  (hchal : sp'.chal = sp.chal) (hauth : sp'.auth = sp.auth)

include hsetup hpub hchal hauth in
/-- **Key answers within `ε` outside a bad event of the setup**: if the key answers are within `ε`
for every secret related to its attribute by `R`, and the setup draws a secret outside `R` with
probability at most `δ`, the experiments are within `n ε + δ` for `n` key queries. -/
theorem closeTo_runWith_key_good {α : Type} {ε δ : ℝ≥0∞} (R : U.Attr → Sig → Prop)
    (hkey : ∀ x σ, R x σ → ∀ C, CloseTo (sp.key σ C) (sp'.key σ C) ε)
    (hδ : ∀ x, (sp.setup x).toOuterMeasure {σ | ¬ R x σ} ≤ δ)
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    ∀ s : GState U Sig, (∀ x σ, s.attr = some x → s.sec = some σ → R x σ) →
      CloseTo (ProbOracleComp.runWith (oracle sp) program s)
        (ProbOracleComp.runWith (oracle sp') program s) (n * ε + δ) := by
  induction hq with
  | pure a n =>
    intro s _
    change CloseTo (ProbOracleComp.runWith (oracle sp) (pure a) s)
      (ProbOracleComp.runWith (oracle sp') (pure a) s) _
    simp only [ProbOracleComp.runWith_pure]
    exact (CloseTo.refl _).mono bot_le
  | liftBind q cont n hcont ih =>
    intro s hR
    by_cases hs : s.attr.isSome
    · exact (closeTo_runWith_key_selected sp sp' hchal hauth R hkey
        (OracleComp.IsCostBounded.liftBind q cont n hcont) s hs hR).mono le_self_add
    have hne : ¬ (keyGenOp : Fin 3) = selectOp := by decide
    have hmono : (n : ℝ≥0∞) * ε + δ ≤ ((n + keyCost q : ℕ) : ℝ≥0∞) * ε + δ := by
      gcongr; exact Nat.le_add_right _ _
    rcases q with k | q
    · rw [← ProbOracleComp.sample_unifFin]
      simp only [ProbOracleComp.runWith_sample_bind]
      exact (CloseTo.bind_right _ fun i _ => ih i s hR).mono hmono
    · change CloseTo (ProbOracleComp.runWith (oracle sp) (ProbOracleComp.query q >>= cont) s)
        (ProbOracleComp.runWith (oracle sp') (ProbOracleComp.query q >>= cont) s) _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rcases s with ⟨attr, sec, msg, bad⟩
      obtain rfl : attr = none := by simpa using hs
      by_cases hsel : q.1 = selectOp
      · rcases hd : decode U.encAttr q.2 with _ | x
        · simp only [oracle, oracleWith, hsel, ↓reduceIte, hd, PMF.pure_bind]
          exact (ih [] _ hR).mono hmono
        · have e0 : oracle sp' q { attr := none, sec := sec, msg := msg, bad := bad } =
              oracle sp q { attr := none, sec := sec, msg := msg, bad := bad } := by
            simp only [oracle, oracleWith, hsel, ↓reduceIte, hd, hsetup, hpub]
          have e1 : oracle sp q { attr := none, sec := sec, msg := msg, bad := bad } =
              (sp.setup x).map fun σ => (sp.pub σ,
                ({ attr := some x, sec := some σ, msg := msg, bad := bad } : GState U Sig)) := by
            simp only [oracle, oracleWith, hsel, ↓reduceIte, hd]
          rw [e0, e1, PMF.bind_map, PMF.bind_map]
          have e := closeTo_bind_good (sp.setup x)
            (fun σ => ProbOracleComp.runWith (oracle sp) (cont (sp.pub σ))
              ({ attr := some x, sec := some σ, msg := msg, bad := bad } : GState U Sig))
            (fun σ => ProbOracleComp.runWith (oracle sp') (cont (sp.pub σ))
              ({ attr := some x, sec := some σ, msg := msg, bad := bad } : GState U Sig))
            (R x) (ε := n * ε) fun σ _ hσ =>
              closeTo_runWith_key_selected sp sp' hchal hauth R hkey (hcont _) _ rfl
                fun x' σ' hx' hσ' => by
                  cases hx'; cases hσ'; exact hσ
          refine (e.mono (add_le_add_right ?_ _)).mono hmono
          exact (toOuterMeasure_eq_ev (sp.setup x) {σ | ¬ R x σ}).symm.le.trans (hδ x)
      · have e : ∀ sp'' : Spec U Sig,
            oracle sp'' q { attr := none, sec := sec, msg := msg, bad := bad } =
              PMF.pure ([], { attr := none, sec := sec, msg := msg, bad := bad }) := by
          intro sp''
          by_cases hk : q.1 = keyGenOp
          · simp only [oracle, oracleWith, hk, hne, ↓reduceIte]
          · simp only [oracle, oracleWith, hsel, hk, ↓reduceIte]
        simp only [e, PMF.pure_bind]
        exact (ih [] _ hR).mono hmono

include hsetup hpub hchal hauth in
/-- **Key answers within `ε` on the support of the setup**: the experiments are within `n ε` for
`n` key queries. -/
theorem closeTo_runWith_key {α : Type} {ε : ℝ≥0∞}
    (hkey : ∀ x, ∀ σ ∈ (sp.setup x).support, ∀ C, CloseTo (sp.key σ C) (sp'.key σ C) ε)
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    CloseTo (ProbOracleComp.runWith (oracle sp) program ({} : GState U Sig))
      (ProbOracleComp.runWith (oracle sp') program {}) (n * ε) := by
  have h := closeTo_runWith_key_good sp sp' hsetup hpub hchal hauth (δ := 0)
    (fun x σ => σ ∈ (sp.setup x).support) (fun x σ hσ => hkey x σ hσ) (fun x => by
      rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff]
      exact Set.disjoint_left.mpr fun σ hσ hn => hn hσ) hq {} (fun x σ h => by simp at h)
  rwa [add_zero] at h

include hsetup hpub hchal hauth in
/-- **Key answers within `ε` on the unauthorized queries**: if the answers to the key queries that
are not authorized for the selected attribute are within `ε` on the support of the setup, the
masked experiments (`Spec.mask`: an authorized query is answered with the empty word and raises
`bad`) are within `n ε` for `n` key queries. -/
theorem closeTo_runWith_key_mask {α : Type} {ε : ℝ≥0∞} (ax : Sig → U.Attr)
    (hax : ∀ x, ∀ σ ∈ (sp.setup x).support, ax σ = x)
    (hkey : ∀ x, ∀ σ ∈ (sp.setup x).support, ∀ C, sp.auth C x = false →
      CloseTo (sp.key σ C) (sp'.key σ C) ε)
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    CloseTo (ProbOracleComp.runWith (oracle (sp.mask ax)) program ({} : GState U Sig))
      (ProbOracleComp.runWith (oracle (sp'.mask ax)) program {}) (n * ε) := by
  refine closeTo_runWith_key (sp.mask ax) (sp'.mask ax) hsetup hpub hchal hauth ?_ hq
  intro x σ hσ C
  have hσ' : σ ∈ (sp.setup x).support := hσ
  simp only [Spec.mask, hauth, hax x σ hσ']
  cases hC : sp.auth C x
  · simpa using hkey x σ hσ' C hC
  · simpa using (CloseTo.refl (PMF.pure ([] : List Bool))).mono bot_le

end General

/-! ### A common ideal key law -/

section Common

variable (sp₀ sp₁ spI : Spec U Sig)
  (hsetup₀ : spI.setup = sp₀.setup) (hpub₀ : spI.pub = sp₀.pub) (hchal₀ : spI.chal = sp₀.chal)
  (hauth₀ : spI.auth = sp₀.auth)
  (hsetup₁ : spI.setup = sp₁.setup) (hpub₁ : spI.pub = sp₁.pub) (hchal₁ : spI.chal = sp₁.chal)
  (hauth₁ : spI.auth = sp₁.auth)

include hsetup₀ hpub₀ hchal₀ hauth₀ hsetup₁ hpub₁ hchal₁ hauth₁ in
/-- **Two key laws close to a common ideal law**: two challengers that differ only in their key
answers, within `ε₀` and `ε₁` of the answers of a common challenger `spI` on the support of the
setup, run experiments within `n ε₀ + n ε₁`. -/
theorem closeTo_runWith_key_common {α : Type} {ε₀ ε₁ : ℝ≥0∞}
    (hkey₀ : ∀ x, ∀ σ ∈ (sp₀.setup x).support, ∀ C, CloseTo (sp₀.key σ C) (spI.key σ C) ε₀)
    (hkey₁ : ∀ x, ∀ σ ∈ (sp₁.setup x).support, ∀ C, CloseTo (sp₁.key σ C) (spI.key σ C) ε₁)
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    CloseTo (ProbOracleComp.runWith (oracle sp₀) program ({} : GState U Sig))
      (ProbOracleComp.runWith (oracle sp₁) program {}) (n * ε₀ + n * ε₁) :=
  (closeTo_runWith_key sp₀ spI hsetup₀ hpub₀ hchal₀ hauth₀ hkey₀ hq).trans
    (closeTo_runWith_key sp₁ spI hsetup₁ hpub₁ hchal₁ hauth₁ hkey₁ hq).symm

include hsetup₀ hpub₀ hchal₀ hauth₀ hsetup₁ hpub₁ hchal₁ hauth₁ in
/-- **Two key laws close to a common ideal law, on the unauthorized queries**: the masked
experiments are within `n ε₀ + n ε₁`. -/
theorem closeTo_runWith_key_mask_common {α : Type} {ε₀ ε₁ : ℝ≥0∞} (ax : Sig → U.Attr)
    (hax : ∀ x, ∀ σ ∈ (spI.setup x).support, ax σ = x)
    (hkey₀ : ∀ x, ∀ σ ∈ (sp₀.setup x).support, ∀ C, sp₀.auth C x = false →
      CloseTo (sp₀.key σ C) (spI.key σ C) ε₀)
    (hkey₁ : ∀ x, ∀ σ ∈ (sp₁.setup x).support, ∀ C, sp₁.auth C x = false →
      CloseTo (sp₁.key σ C) (spI.key σ C) ε₁)
    {program : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α} {n : ℕ}
    (hq : KeyBounded program n) :
    CloseTo (ProbOracleComp.runWith (oracle (sp₀.mask ax)) program ({} : GState U Sig))
      (ProbOracleComp.runWith (oracle (sp₁.mask ax)) program {}) (n * ε₀ + n * ε₁) :=
  (closeTo_runWith_key_mask sp₀ spI hsetup₀ hpub₀ hchal₀ hauth₀ ax (hsetup₀ ▸ hax) hkey₀ hq).trans
    (closeTo_runWith_key_mask sp₁ spI hsetup₁ hpub₁ hchal₁ hauth₁ ax (hsetup₁ ▸ hax) hkey₁
      hq).symm

end Common

/-! ### The key queries of a circuit program

Every oracle node a circuit program runs is paid at least one step of exact work, so a program
makes at most `Program.cost` queries on every path (`isQueryBounded_runOracle`), hence at most
that many key queries (`keyBounded_runOracle`, `keyBounded_runOracle_costWith`). The proof follows
`Node.run` in the monad of `Program.runOracle`, with `QB x n`: the run `x` makes at most `n`
queries whether it fails or not. -/

section Cost
variable {ops : ℕ}

/-- The monad of `Program.runOracle`. -/
abbrev RunM (ops : ℕ) := OptionT (ProbOracleComp (Program.Spec ops))

/-- A run makes at most `n` queries on every path. -/
def QB {α : Type} (x : RunM ops α) (n : ℕ) : Prop := ProbOracleComp.IsQueryBounded x.run n

theorem QB.mono {α : Type} {x : RunM ops α} {n k : ℕ} (h : QB x n) (hnk : n ≤ k) : QB x k :=
  OracleComp.IsCostBounded.mono h hnk

theorem QB.pure {α : Type} (a : α) : QB (pure a : RunM ops α) 0 := by
  unfold QB; rw [OptionT.run_pure]; exact .pure _ 0

theorem QB.failure {α : Type} : QB (failure : RunM ops α) 0 := by
  unfold QB; rw [OptionT.run_failure]; exact .pure _ 0

theorem QB.bind {α β : Type} {x : RunM ops α} {f : α → RunM ops β} {n k : ℕ} (hx : QB x n)
    (hf : ∀ a, QB (f a) k) : QB (x >>= f) (n + k) := by
  unfold QB; rw [OptionT.run_bind]
  refine OracleComp.IsCostBounded.bind hx fun o => ?_
  cases o with
  | none => exact .pure _ k
  | some a => exact hf a

theorem QB.bind0 {α β : Type} {x : RunM ops α} {f : α → RunM ops β} (hx : QB x 0)
    (hf : ∀ a, QB (f a) 0) : QB (x >>= f) 0 := hx.bind hf

theorem QB.lift {α : Type} {y : ProbOracleComp (Program.Spec ops) α} {n : ℕ}
    (h : y.IsQueryBounded n) : QB (OptionT.lift y : RunM ops α) n := by
  unfold QB; rw [OptionT.run_lift]
  simpa using OracleComp.IsCostBounded.bind h fun a => .pure (some a) 0

theorem QB.guardM (b : Bool) : QB (guardM b : RunM ops Unit) 0 := by
  unfold SigabaNeo.Circuit.guardM; split
  · exact QB.pure ()
  · exact QB.failure

theorem QB.get (s : Store) (b : String) : QB (Store.get s b : RunM ops (Array ℕ)) 0 := by
  unfold Store.get; split
  · exact QB.pure _
  · exact QB.failure

theorem QB.readRef (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    QB (readRef κ s env r c : RunM ops (List ℕ)) 0 := by
  unfold SigabaNeo.Circuit.readRef
  exact (QB.get s r.buf).bind0 fun a => (QB.guardM _).bind0 fun _ => QB.pure _

theorem QB.writeRef (impl : Implementation) (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref)
    (xs : List ℕ) : QB (writeRef impl κ s env r xs : RunM ops Store) 0 := by
  unfold SigabaNeo.Circuit.writeRef
  refine (QB.get s r.buf).bind0 fun a => ?_
  split
  · exact (QB.guardM _).bind0 fun _ => (QB.guardM _).bind0 fun _ => QB.pure _
  · exact QB.failure

theorem QB.mapM0 {α β : Type} {g : α → RunM ops β} (hg : ∀ a, QB (g a) 0) :
    ∀ l : List α, QB (l.mapM g) 0
  | [] => by rw [List.mapM_nil]; exact QB.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hg a).bind0 fun _ => (QB.mapM0 hg l).bind0 fun _ => QB.pure _

theorem QB.foldlM {α β : Type} {g : β → α → RunM ops β} {c : α → ℕ}
    (hg : ∀ b a, QB (g b a) (c a)) : ∀ (l : List α) (b : β), QB (l.foldlM g b) (l.map c).sum
  | [], b => by rw [List.foldlM_nil]; exact QB.pure _
  | a :: l, b => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    exact (hg b a).bind fun b' => QB.foldlM hg l b'

theorem QB.foldlM0 {α β : Type} {g : β → α → RunM ops β} (hg : ∀ b a, QB (g b a) 0)
    (l : List α) (b : β) : QB (l.foldlM g b) 0 := by
  have h := QB.foldlM (c := fun _ => 0) hg l b
  simpa using h

theorem QB.coins (n : ℕ) : QB ((Program.handler (ops := ops)).coins n) 0 :=
  QB.lift (ProbOracleComp.IsQueryBounded.sample _)

theorem QB.oracle (o : String) (ins : List (List ℕ × ℕ)) (outs : List (ℕ × ℕ)) :
    QB ((Program.handler (ops := ops)).oracle o ins outs) 1 := by
  unfold Program.handler
  dsimp only
  split
  · split
    · exact (QB.lift (ProbOracleComp.IsQueryBounded.query _)).bind (k := 0) fun _ => QB.pure _
    · exact QB.failure.mono (Nat.zero_le _)
  · exact QB.failure.mono (Nat.zero_le _)

variable (impl : Implementation) (κ : ℕ)

mutual
/-- A node makes at most as many queries as its exact work. -/
theorem QB.node : ∀ (n : Node) (env : String → ℕ) (s : Store),
    QB (Node.run impl κ (Program.handler (ops := ops)) n env s) (Program.exactWork impl κ n env)
  | .call op ps ins outs, env, s => by
    rw [Node.run]
    refine QB.mono ?_ (Nat.zero_le _)
    refine (QB.guardM _).bind0 fun _ => (QB.mapM0 (fun _ => QB.readRef _ _ _ _ _) _).bind0
      fun _ => (QB.guardM _).bind0 fun _ => (QB.guardM _).bind0 fun _ => (QB.coins _).bind0
      fun _ => (QB.guardM _).bind0 fun _ => QB.foldlM0 (fun _ _ => QB.writeRef _ _ _ _ _ _) _ _
  | .seq ns, env, s => by rw [Node.run, Program.exactWork]; exact QB.nodes ns env s
  | .parallel i n b, env, s => by
    rw [Node.run, Program.exactWork]
    refine (QB.foldlM (c := fun k => Program.exactWork impl κ b (bindVar env i k))
      (fun s k => QB.node b _ s) _ s).mono (List.sum_le_sum fun k _ => Nat.le_add_right _ _)
  | .loop i n b, env, s => by
    rw [Node.run, Program.exactWork]
    refine (QB.foldlM (c := fun k => Program.exactWork impl κ b (bindVar env i k))
      (fun s k => QB.node b _ s) _ s).mono (List.sum_le_sum fun k _ => Nat.le_add_right _ _)
  | .until i mm stop b, env, s => by
    rw [Node.run, Program.exactWork]
    refine QB.mono (n := ((List.range (mm.eval κ env)).map fun k =>
      Program.exactWork impl κ b (bindVar env i k)).sum + 0) ?_ ?_
    · refine QB.bind (QB.foldlM (c := fun k => Program.exactWork impl κ b (bindVar env i k))
        (fun p k => ?_) _ _) fun p => QB.pure _
      obtain ⟨s', done⟩ := p
      dsimp only
      split
      · exact (QB.pure _).mono (Nat.zero_le _)
      · exact (QB.node b _ s').bind (k := 0) fun _ => (QB.readRef _ _ _ _ _).bind0
          fun _ => QB.pure _
    · rw [Nat.add_zero]; exact List.sum_le_sum fun k _ => Nat.le_add_right _ _
  | .copy d src c, env, s => by
    rw [Node.run]
    exact QB.mono ((QB.readRef _ _ _ _ _).bind0 fun _ => QB.writeRef _ _ _ _ _ _) (Nat.zero_le _)
  | .select d c a b, env, s => by
    rw [Node.run]
    exact QB.mono ((QB.readRef _ _ _ _ _).bind0 fun _ => (QB.readRef _ _ _ _ _).bind0
      fun _ => QB.writeRef _ _ _ _ _ _) (Nat.zero_le _)
  | .gather d buf x, env, s => by
    rw [Node.run]
    refine QB.mono ((QB.readRef _ _ _ _ _).bind0 fun k => (QB.get _ _).bind0 fun a => ?_)
      (Nat.zero_le _)
    split
    · exact QB.writeRef _ _ _ _ _ _
    · exact QB.failure
  | .oracle o ins outs, env, s => by
    rw [Node.run]
    refine QB.mono (n := 1) ?_ (by
      rw [Program.exactWork] <;> first | exact Nat.le_add_right _ _ | (intros; contradiction))
    refine QB.bind (n := 0) (QB.mapM0 (fun rc => (QB.readRef _ _ _ _ _).bind0 fun _ => QB.pure _) _)
      fun xs => QB.bind (n := 0) (QB.guardM _) fun _ => QB.bind (k := 0) (QB.oracle _ _ _)
      fun ys => (QB.guardM _).bind0 fun _ => QB.foldlM0 (fun s rcy =>
        (QB.guardM _).bind0 fun _ => QB.writeRef _ _ _ _ _ _) _ _
  | .invoke .., env, s => by rw [Node.run]; exact QB.failure.mono (Nat.zero_le _)

theorem QB.nodes : ∀ (ns : List Node) (env : String → ℕ) (s : Store),
    QB (Node.runAll impl κ (Program.handler (ops := ops)) ns env s)
      (Program.exactWorkAll impl κ ns env)
  | [], env, s => by rw [Node.runAll, Program.exactWorkAll]; exact QB.pure s
  | n :: ns, env, s => by
    rw [Node.runAll, Program.exactWorkAll]
    exact (QB.node n env s).bind fun s' => QB.nodes ns env s'
end

/-- An algorithm makes at most as many queries as the exact work of its body. -/
theorem QB.run (alg : String) (inputs : List (Array ℕ)) {a : Algorithm}
    (ha : impl.algorithm? alg = some a) :
    QB (impl.run κ (Program.handler (ops := ops)) alg inputs)
      (Program.exactWork impl κ (impl.body a) (impl.sizeEnv κ)) := by
  unfold Implementation.run
  rw [ha]
  dsimp only
  refine QB.mono (n := 0 + (0 + (Program.exactWork impl κ (impl.body a) (impl.sizeEnv κ) + 0)))
    ?_ (by omega)
  exact (QB.guardM _).bind fun _ => (QB.guardM _).bind fun _ => (QB.node impl κ _ _ _).bind
    fun _ => QB.mapM0 (fun _ => QB.get _ _) _

/-- **A program makes at most `cost` queries** on every path: every oracle node it runs is paid
at least one step of exact work. -/
theorem isQueryBounded_runOracle (P : Program ops) (x : List Bool) :
    (P.runOracle x).IsQueryBounded P.cost := by
  unfold Program.runOracle
  rcases ha : P.circuit.algorithm? P.alg with _ | a
  · exact .pure _ _
  · dsimp only
    refine OracleComp.IsCostBounded.mono (n := Program.exactWork P.circuit P.κ (P.circuit.body a)
      (P.circuit.sizeEnv P.κ) + 0) ?_ (by have := P.exactWork_le_cost ha; omega)
    refine OracleComp.IsCostBounded.bind (QB.run P.circuit P.κ P.alg _ ha) fun r => ?_
    cases r <;> exact .pure _ 0

/-- A program makes at most `cost` key queries. -/
theorem keyBounded_runOracle (P : Program 3) (x : List Bool) : KeyBounded (P.runOracle x) P.cost :=
  KeyBounded.of_isQueryBounded (isQueryBounded_runOracle P x)

/-- A program makes at most `costWith c` key queries, for every charge `c` of its queries. -/
theorem keyBounded_runOracle_costWith (P : Program 3) (c : Fin 3 × List Bool → ℕ) (x : List Bool) :
    KeyBounded (P.runOracle x) (P.costWith c) :=
  (keyBounded_runOracle P x).mono (P.cost_le_costWith c)

end Cost

end AdvancedCryptography.PE.Generic
