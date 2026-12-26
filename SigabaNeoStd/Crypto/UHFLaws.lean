import SigabaNeoStd.Primitives.UHF
import SigabaNeoStd.Primitives.EpsUHF
import SigabaNeoStd.Primitives.MultiQueryUHF
import SigabaNeoStd.Primitives.EpsDUF
import SigabaNeoStd.Primitives.EpsPUF

namespace SigabaNeo.Primitives

/-! ## Proofs for hashes that are functions of the key and the message -/

namespace UHF

open SigabaNeo.DSL

/-- On keys of `ℓ` bits and messages, the call `H k m` outputs the word `W k m` with
probability `1`. -/
def HashIs (keyLen : ℕ) (lens : Finset ℕ) (H : Bits → Bits → AlgCall Bits)
    (W : Bits → Bits → Bits) : Prop :=
  ∀ k m, IsKey keyLen k → IsMsg lens m → (H k m).law = PMF.pure [W k m]

theorem isKey_of_mem {n : ℕ} {k : Bits} (hk : k ∈ (uniformWord n).support) : IsKey n k :=
  Cslib.BitString.length_of_mem_support_uniformList hk

/-- A call that surely outputs `w` runs its continuation on `w`. -/
theorem drain_call_pure {α : Type} {H : AlgCall Bits} {w : Bits} (hH : H.law = PMF.pure [w])
    (k : Bits → Prog α) (o : Bits) (c : Ctx) :
    Prog.drain (Drawable.prog H k) o c = Prog.drain (k w) o c := by
  rw [Prog.drain_drawable_call, hH, PMF.pure_bind]
  simp only [Prog.decodeOuts_single, Prog.fromBits_word]

/-- A call that surely outputs `w` runs its continuation on `w`. -/
theorem advance_call_pure {α : Type} {H : AlgCall Bits} {w : Bits} (hH : H.law = PMF.pure [w])
    (k : Bits → Prog α) (c : Ctx) :
    Prog.advance (Drawable.prog H k) c = Prog.advance (k w) c := by
  rw [Prog.advance_drawable_call, hH, PMF.pure_bind]
  simp only [Prog.decodeOuts_single, Prog.fromBits_word]

/-- The probability of an event of a function of a uniform `n`-bit word, from a count. -/
theorem prob_uniformWord_le {γ : Type} (n : ℕ) (F : Bits → γ) (E : γ → Bool) (c : ℕ)
    (hc : (Finset.univ.filter fun r : Fin n → Bool => E (F (List.ofFn r)) = true).card ≤ c) :
    DSL.prob ((uniformWord n).map F) E ≤ (c : ℝ) / 2 ^ n := by
  unfold DSL.prob
  rw [uniformWord, Cslib.BitString.toOuterMeasure_map_uniformList_toReal]
  gcongr
  exact_mod_cast le_trans (Finset.card_le_card fun r hr => by simpa using hr) hc

open Classical in
/-- **Adaptive answers over a uniform key.** An adversary that sees `g k` for a uniform `n`-bit key
`k` and answers with a law `ν (g k)` wins with probability at most `c / 2^n` as soon as every
deterministic answer `f (g k)` wins for at most `c` keys. -/
theorem prob_adaptive_le {T X : Type} (n : ℕ) (g : List Bool → T) (ν : T → PMF X)
    (win : List Bool → X → Prop) (c : ℕ)
    (hc : ∀ f : T → X, (Finset.univ.filter fun r : Fin n → Bool =>
      win (List.ofFn r) (f (g (List.ofFn r)))).card ≤ c) :
    ((uniformWord n).bind fun k => (ν (g k)).map fun x => decide (win k x)).toOuterMeasure
      {b | b = true} ≤ (c : ENNReal) / 2 ^ n := by
  let G : (Fin n → Bool) → T := fun r => g (List.ofFn r)
  let Wn : (Fin n → Bool) → X → Prop := fun r x => win (List.ofFn r) x
  let cnt : T → X → ℕ := fun t x => (Finset.univ.filter fun r => G r = t ∧ Wn r x).card
  have hX : ∀ t, ∃ x, ∀ y, cnt t y ≤ cnt t x := by
    intro t
    obtain ⟨x0, -⟩ := (ν t).support_nonempty
    have hbdd : BddAbove (Set.range (cnt t)) := ⟨Fintype.card (Fin n → Bool), by
      rintro _ ⟨y, rfl⟩; exact Finset.card_le_univ _⟩
    obtain ⟨x, hx⟩ := Nat.sSup_mem (⟨cnt t x0, x0, rfl⟩ : (Set.range (cnt t)).Nonempty) hbdd
    exact ⟨x, fun y => hx ▸ le_csSup hbdd ⟨y, rfl⟩⟩
  choose f hf using hX
  let I : Finset T := Finset.univ.image G
  -- the probability as a finite sum
  have hL : ((uniformWord n).bind fun k => (ν (g k)).map fun x => decide (win k x)).toOuterMeasure
      {b | b = true} = (2 ^ n)⁻¹ * ∑ r, (ν (G r)).toOuterMeasure {x | Wn r x} := by
    rw [uniformWord, Cslib.BitString.uniformList, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Function.comp_apply, PMF.toOuterMeasure_map_apply]
    congr 2
    · push_cast; rfl
    · ext x; simp [Wn]
  -- grouping the keys by the answer they show
  have hA : ∑ r, (ν (G r)).toOuterMeasure {x | Wn r x} =
      ∑ t ∈ I, ∑ r ∈ Finset.univ.filter (fun r => G r = t), (ν t).toOuterMeasure {x | Wn r x} := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G) (t := I)
      (fun r _ => Finset.mem_image_of_mem G (Finset.mem_univ r))]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.mp hr).2]
  have hB : ∀ t, ∑ r ∈ Finset.univ.filter (fun r => G r = t), (ν t).toOuterMeasure {x | Wn r x}
      ≤ cnt t (f t) := by
    intro t
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    calc ∑' x, ∑ r ∈ Finset.univ.filter (fun r => G r = t), {x | Wn r x}.indicator (ν t) x
        = ∑' x, (cnt t x : ENNReal) * ν t x := by
          refine tsum_congr fun x => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_filter]
      _ ≤ ∑' x, (cnt t (f t) : ENNReal) * ν t x := by
          gcongr with x
          exact hf t x
      _ = cnt t (f t) := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hC : ∑ t ∈ I, cnt t (f t) = (Finset.univ.filter fun r => Wn r (f (G r))).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G) (t := I)
      (fun r _ => Finset.mem_image_of_mem G (Finset.mem_univ r))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.filter_filter]
    show (Finset.univ.filter _).card = _
    congr 1
    refine Finset.filter_congr fun r _ => ?_
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
  rw [hL, hA, ENNReal.div_eq_inv_mul]
  gcongr
  calc ∑ t ∈ I, ∑ r ∈ Finset.univ.filter (fun r => G r = t), (ν t).toOuterMeasure {x | Wn r x}
      ≤ ∑ t ∈ I, (cnt t (f t) : ENNReal) := Finset.sum_le_sum fun t _ => hB t
    _ = ((∑ t ∈ I, cnt t (f t) : ℕ) : ENNReal) := by push_cast; rfl
    _ ≤ c := by rw [hC]; exact_mod_cast hc f

/-- **Well-formed digests**: if `W` never takes a bad value on keys and messages, the adversary
never wins the well-formedness game. -/
theorem wellFormed_game {ops : ℕ} {keyLen : ℕ} {lens : Finset ℕ} {H : Bits → Bits → AlgCall Bits}
    {W : Bits → Bits → Bits} (hH : HashIs keyLen lens H W) (Bad : Bits → Prop)
    (hW : ∀ k m, IsKey keyLen k → IsMsg lens m → ¬ Bad (W k m)) (pw : Bits) {X : Ext} (hX : X.advOps = 0) :
    PrLe ops (Prog.recv fun x : Bits × Bits => match x with
      | (k, m) => Prog.require (IsKey keyLen k ∧ IsMsg lens m)
          (Drawable.prog (H k m) fun t => Prog.ret (Bad t))) pw X 0 := by
  refine PrLe.of_forall_inputs (fun ⟨k, m⟩ => Prog.closed_require _
    (Prog.closed_drawable_call _ fun _ => Prog.closed_ret _)) hX le_rfl fun ⟨k, m⟩ _ => ?_
  by_cases hP : IsKey keyLen k ∧ IsMsg lens m
  · simp only
    rw [Prog.drain_require, if_pos hP, drain_call_pure (hH k m hP.1 hP.2), Prog.drain_ret]
    simp [DSL.prob, Result.event, hW k m hP.1 hP.2]
  · simp [hP, DSL.prob, Result.event, Ctx.violate]

/-- **Universality from a count**: if two distinct messages collide under `W` for at most `c` of the
`2^ℓ` keys, the adversary wins Attack Game 7.1 with probability at most `c / 2^ℓ`. -/
theorem universal_game {ops : ℕ} {keyLen : ℕ} {lens : Finset ℕ} {H : Bits → Bits → AlgCall Bits}
    {W : Bits → Bits → Bits} (hH : HashIs keyLen lens H W) (c : ℕ)
    (hc : ∀ m₀ m₁, IsMsg lens m₀ → IsMsg lens m₁ → m₀ ≠ m₁ →
      (Finset.univ.filter fun r : Fin keyLen → Bool =>
        W (List.ofFn r) m₀ = W (List.ofFn r) m₁).card ≤ c) (pw : Bits) {X : Ext} (hX : X.advOps = 0) :
    PrLe ops (Prog.recv fun x : Bits × Bits => match x with
      | (m₀, m₁) => Prog.require (IsMsg lens m₀ ∧ IsMsg lens m₁ ∧ m₀ ≠ m₁)
          (Drawable.prog (uniformWord keyLen) fun k => Drawable.prog (H k m₀) fun t₀ =>
            Drawable.prog (H k m₁) fun t₁ => Prog.ret (t₀ = t₁))) pw X ((c : ℝ) / 2 ^ keyLen) := by
  refine PrLe.of_forall_inputs (fun ⟨m₀, m₁⟩ => Prog.closed_require _
    (Prog.closed_drawable _ fun _ => Prog.closed_drawable_call _ fun _ =>
      Prog.closed_drawable_call _ fun _ => Prog.closed_ret _)) hX (by positivity)
    fun ⟨m₀, m₁⟩ _ => ?_
  by_cases hP : IsMsg lens m₀ ∧ IsMsg lens m₁ ∧ m₀ ≠ m₁
  · simp only
    rw [Prog.drain_require, if_pos hP, Prog.drain_drawable,
      Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun k => Prog.drain (Prog.ret (W k m₀ = W k m₁)) [] { ext := X })
      fun k hk => by
        rw [drain_call_pure (hH k m₀ (isKey_of_mem hk) hP.1),
          drain_call_pure (hH k m₁ (isKey_of_mem hk) hP.2.1)]]
    simp only [Prog.drain_ret]
    refine le_of_eq_of_le ?_ (prob_uniformWord_le _
      (fun k => (Prog.ret (W k m₀ = W k m₁), ({ ext := X } : Ctx)))
      (fun e => Result.event ⟨[], e.1, e.2⟩) c ?_)
    · rw [← PMF.bind_pure_comp]; rfl
    refine le_trans (Finset.card_le_card fun r hr => ?_) (hc m₀ m₁ hP.1 hP.2.1 hP.2.2)
    simpa [Result.event, Prog.ret] using hr
  · have : (0 : ℝ) ≤ (c : ℝ) / 2 ^ keyLen := by positivity
    simpa [hP, DSL.prob, Result.event, Ctx.violate] using this

open Classical in
/-- **Pairwise unpredictability from a count** (Attack Game 7.5): if for every first message `m₀`
and every function `f` from the answer to the output `(m₁, t₁)` the adversary `(m₀, f)` wins for
at most `c` of the `2^ℓ` keys, every adversary wins with probability at most `c / 2^ℓ`. -/
theorem puf_game {ops : ℕ} {keyLen : ℕ} {lens : Finset ℕ} {H : Bits → Bits → AlgCall Bits}
    {W : Bits → Bits → Bits} (hH : HashIs keyLen lens H W) (c : ℕ)
    (hc : ∀ m₀, IsMsg lens m₀ → ∀ f : Bits → Bits × Bits,
      (Finset.univ.filter fun r : Fin keyLen → Bool =>
        IsMsg lens (f (W (List.ofFn r) m₀)).1 ∧ (f (W (List.ofFn r) m₀)).1 ≠ m₀ ∧
          W (List.ofFn r) (f (W (List.ofFn r) m₀)).1 = (f (W (List.ofFn r) m₀)).2).card ≤ c)
    (pw : Bits) {X : Ext} (hX : X.advOps = 0) :
    PrLe ops (Prog.recv fun m₀ : Bits => Prog.require (IsMsg lens m₀)
      (Drawable.prog (uniformWord keyLen) fun k => Drawable.prog (H k m₀) fun t₀ =>
        Prog.give t₀ (Prog.recv fun x : Bits × Bits => match x with
          | (m₁, t₁) => Prog.require (IsMsg lens m₁ ∧ m₁ ≠ m₀)
              (Drawable.prog (H k m₁) fun t => Prog.ret (t = t₁))))) pw X
      ((c : ℝ) / 2 ^ keyLen) := by
  -- the second round, after the key `k` and the first message `m₀`
  let K2 : Bits → Bits → Bits × Bits → Prog Bool := fun k m₀ x => match x with
    | (m₁, t₁) => Prog.require (IsMsg lens m₁ ∧ m₁ ≠ m₀)
        (Drawable.prog (H k m₁) fun t => Prog.ret (t = t₁))
  have hK2 : ∀ k m₀ x, (K2 k m₀ x).Closed := fun k m₀ ⟨m₁, t₁⟩ =>
    Prog.closed_require _ (Prog.closed_drawable_call _ fun _ => Prog.closed_ret _)
  -- the first round
  have hadv : ∀ m₀, IsMsg lens m₀ →
      Prog.advance (Prog.require (IsMsg lens m₀)
        (Drawable.prog (uniformWord keyLen) fun k => Drawable.prog (H k m₀) fun t₀ =>
          Prog.give t₀ (Prog.recv (K2 k m₀)))) { ext := X } =
      (uniformWord keyLen).map fun k => ([W k m₀], Prog.recv (K2 k m₀), ({ ext := X } : Ctx)) := by
    intro m₀ hm₀
    simp only [Prog.advance_require, hm₀, ite_true, Prog.advance_drawable]
    rw [← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [advance_call_pure (hH k m₀ (isKey_of_mem hk) hm₀), Prog.advance_give,
      Prog.advance_recv, PMF.pure_map]
    rfl
  show PrLe ops (.receive (Prog.recvK fun m₀ : Bits => Prog.require (IsMsg lens m₀)
    (Drawable.prog (uniformWord keyLen) fun k => Drawable.prog (H k m₀) fun t₀ =>
      Prog.give t₀ (Prog.recv (K2 k m₀))))) pw X _
  refine PrLe.of_two_rounds hX (fun m₀ r hr => ?_) (by positivity) fun m₀ ν _ => ?_
  · simp only [Prog.recvK, Prog.fromBits_word] at hr
    by_cases hm₀ : IsMsg lens m₀
    · rw [hadv m₀ hm₀, PMF.mem_support_map_iff] at hr
      obtain ⟨k, -, rfl⟩ := hr
      refine ⟨rfl, rfl, fun k₂ hk₂ x => ?_⟩
      cases hk₂
      exact recvK_closed (hK2 k m₀) x
    · simp only [Prog.advance_require, hm₀, ite_false, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨rfl, rfl, nofun⟩
  · have hpos : (0 : ℝ) ≤ (c : ℝ) / 2 ^ keyLen := by positivity
    simp only [twoRoundEnd, Prog.recvK, Prog.fromBits_word]
    by_cases hm₀ : IsMsg lens m₀
    swap
    · simpa [hm₀, DSL.prob, Result.event, Ctx.violate] using hpos
    rw [hadv m₀ hm₀, PMF.bind_map]
    -- the win as a function of the key and the second message
    let win : Bits → Bits → Prop := fun k x => ∃ m₁ t₁, (fromBits x : Option (Bits × Bits)) =
      some (m₁, t₁) ∧ IsMsg lens m₁ ∧ m₁ ≠ m₀ ∧ t₁ = W k m₁
    -- the second `receive` ignores exactly the words that encode no pair
    have hign : ∀ k, (fun x => Prog.recvK (K2 k m₀) x = Prog.ignore) =
        fun x => (fromBits x : Option (Bits × Bits)) = none := fun k => funext fun x => by
      unfold Prog.recvK
      rcases (fromBits x : Option (Bits × Bits)) with _ | ⟨m₁, t₁⟩ <;> simp [K2]
    have hb := prob_adaptive_le keyLen (fun k => [W k m₀])
      (fun t => ν t fun x => (fromBits x : Option (Bits × Bits)) = none) win c fun f => by
      let f' : Bits → Bits × Bits := fun t => ((fromBits (f [t]) : Option (Bits × Bits))).getD (m₀, [])
      refine le_trans (Finset.card_le_card fun r hr => ?_) (hc m₀ hm₀ f')
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, win] at hr ⊢
      obtain ⟨m₁, t₁, hd, h1, h2, h3⟩ := hr
      simp only [f', hd, Option.getD_some]
      exact ⟨h1, h2, h3.symm⟩
    have hne : (c : ENNReal) / 2 ^ keyLen ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top c) (by positivity)
    have hprob : ∀ {γ : Type} (μ : PMF γ) (E : γ → Bool),
        DSL.prob μ E = ((μ.map E).toOuterMeasure {b | b = true}).toReal := by
      intro γ μ E
      unfold DSL.prob
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hprob]
    refine (ENNReal.toReal_mono hne (le_of_eq_of_le ?_ hb)).trans (le_of_eq ?_)
    · refine congrArg (fun μ : PMF Bool => μ.toOuterMeasure {b | b = true}) ?_
      rw [PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      simp only [Function.comp, Prog.recv, PMF.map_bind]
      rw [hign k, ← PMF.bind_pure_comp]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      simp only [Function.comp, Prog.recvK]
      rcases hx : (fromBits x : Option (Bits × Bits)) with _ | ⟨m₁, t₁⟩
      · simp [win, hx, Result.event]
      · simp only [K2]
        by_cases hP : IsMsg lens m₁ ∧ m₁ ≠ m₀
        · rw [Prog.drain_require, if_pos hP, drain_call_pure (hH k m₁ (isKey_of_mem hk) hP.1),
            Prog.drain_ret, PMF.pure_map]
          simp [win, hx, Result.event, hP]
          exact congrArg PMF.pure (decide_eq_decide.mpr eq_comm)
        · rw [Prog.drain_require, if_neg hP, PMF.pure_map]
          simp only [not_and_or, not_not] at hP
          rcases hP with h | h <;> simp [win, hx, Result.event, Ctx.violate, h]
    · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

end UHF

end SigabaNeo.Primitives
