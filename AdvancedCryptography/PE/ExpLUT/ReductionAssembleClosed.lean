import PE.ExpLUT.ReductionCircuit
import SigabaNeoStd.Circuit.OracleXf.Sim

/-!
# The body of the reduction

The replacement `handle C q` of the reduction commutes with substitution and renaming
(`handle_commutes`) and has no `invoke` (`handle_inline`), so the body of `main` in the reduction's
circuit is the setup, the transformed expanded body of the adversary's algorithm and the selection
check (`body_rcircuit`).

The own algorithms (`ownNode C alg`) are closed: every size variable is bound by a loop and every
buffer is fresh for the adversary's prefix. This is checked once on the own code `ownRaw`, before
its named sizes are replaced (`nOK`, `ownOK_eq`), and carried through the substitution
(`nOK_map_osub`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf

namespace Body

/-! ### Closed nodes -/

/-- Every variable of the expression satisfies `ok`. -/
def sOK (ok : String → Bool) : {idx : Size.Kind} → [Fact (idx = .exact)] → Size idx → Bool
  | _, _, .var x => ok x
  | _, _, .add a b | _, _, .mul a b => sOK ok a && sOK ok b
  | _, _, .clog2 a | _, _, .pow2 a | _, _, .nthRoot _ a => sOK ok a
  | _, _, _ => true

/-- The buffer of the reference satisfies `bk`, every variable of its index satisfies `ok`. -/
def rOK (ok bk : String → Bool) (r : Ref) : Bool :=
  bk r.buf && sOK ok r.idx.base && r.idx.terms.all fun t => ok t.1 && sOK ok t.2

mutual
/-- Every free variable of the node satisfies `ok`, every buffer satisfies `bk`, and the node has
neither an `oracle` nor an `invoke`. -/
def nOK (ok bk : String → Bool) : Node → Bool
  | .call _ ps ins outs => ps.all (sOK ok) && ins.all (rOK ok bk) && outs.all (rOK ok bk)
  | .seq ns => nOKAll ok bk ns
  | .parallel i n b | .loop i n b => sOK ok n && nOK (fun x => x == i || ok x) bk b
  | .until i m s b => sOK ok m && rOK ok bk s && nOK (fun x => x == i || ok x) bk b
  | .copy d s c => rOK ok bk d && rOK ok bk s && sOK ok c
  | .select d c a b => rOK ok bk d && rOK ok bk c && rOK ok bk a && rOK ok bk b
  | .gather d buf x => rOK ok bk d && bk buf && rOK ok bk x
  | .oracle .. => false
  | .invoke .. => false

/-- `nOK` on a list. -/
def nOKAll (ok bk : String → Bool) : List Node → Bool
  | [] => true
  | n :: ns => nOK ok bk n && nOKAll ok bk ns
end

theorem nOKAll_eq (ok bk : String → Bool) (ns : List Node) :
    nOKAll ok bk ns = ns.all (nOK ok bk) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [nOKAll, ih]

/-! ### A closed node is fixed by the substitutions of its free variables -/

section Fixed

variable (bk : String → Bool) (ρ : String → String) (hρ : ∀ b, bk b = true → ρ b = b)

theorem sOK_subst (ok : String → Bool) (τ : String → Option Size)
    (h : ∀ x, ok x = true → τ x = none) : ∀ s : Size, sOK ok s = true → s.subst τ = s
  | .const _, _ => rfl
  | .kappa, _ => rfl
  | .var x, hs => by simp [Size.subst, h x hs]
  | .add a b, hs => by
    simp only [sOK, Bool.and_eq_true] at hs
    simp only [Size.subst, sOK_subst ok τ h a hs.1, sOK_subst ok τ h b hs.2]
  | .mul a b, hs => by
    simp only [sOK, Bool.and_eq_true] at hs
    simp only [Size.subst, sOK_subst ok τ h a hs.1, sOK_subst ok τ h b hs.2]
  | .clog2 a, hs => by simp only [sOK] at hs; simp only [Size.subst, sOK_subst ok τ h a hs]
  | .pow2 a, hs | .nthRoot _ a, hs => by
    simp only [sOK] at hs
    simp only [Size.subst, sOK_subst ok τ h a hs]

include hρ in
theorem rOK_map (ok : String → Bool) (τ : String → Option Size)
    (h : ∀ x, ok x = true → τ x = none) (r : Ref) (hr : rOK ok bk r = true) :
    (r.subst τ).rename ρ = r := by
  obtain ⟨buf, base, terms⟩ := r
  simp only [rOK, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hb, hbase⟩, ht⟩ := hr
  have hp : terms.partition (fun t => (τ t.1).isSome) = ([], terms) := by
    rw [List.partition_eq_filter_filter]
    congr 1
    · rw [List.filter_eq_nil_iff]
      intro t htm
      simp [h t.1 (ht t htm).1]
    · rw [List.filter_eq_self]
      intro t htm
      simp [h t.1 (ht t htm).1]
  simp only [Ref.subst, Ref.rename, Index.subst, hp, List.foldl_nil, hρ buf hb,
    sOK_subst ok τ h base hbase]
  congr 2
  conv_rhs => rw [← List.map_id terms]
  refine List.map_congr_left fun t htm => ?_
  simp [sOK_subst ok τ h t.2 (ht t htm).2]

theorem map_all_subst (ok : String → Bool) (τ : String → Option Size)
    (h : ∀ x, ok x = true → τ x = none) (ps : List Size) (hps : ps.all (sOK ok) = true) :
    ps.map (·.subst τ) = ps := by
  conv_rhs => rw [← List.map_id ps]
  refine List.map_congr_left fun s hs => ?_
  exact sOK_subst ok τ h s (List.all_eq_true.mp hps s hs)

include hρ in
theorem map_all_ref (ok : String → Bool) (τ : String → Option Size)
    (h : ∀ x, ok x = true → τ x = none) (rs : List Ref) (hrs : rs.all (rOK ok bk) = true) :
    rs.map (fun r : Ref => (r.subst τ).rename ρ) = rs := by
  conv_rhs => rw [← List.map_id rs]
  refine List.map_congr_left fun r hr => ?_
  exact rOK_map bk ρ hρ ok τ h r (List.all_eq_true.mp hrs r hr)

theorem bind_ok (ok : String → Bool) (τ : String → Option Size) (i : String)
    (h : ∀ x, ok x = true → τ x = none) :
    ∀ x, (x == i || ok x) = true → (if x = i then none else τ x) = none := by
  intro x hx
  by_cases e : x = i
  · simp [e]
  · simp only [e, ite_false]
    have : ok x = true := by simpa [e] using hx
    exact h x this

include hρ in
mutual
theorem nOK_map : ∀ (n : Node) (ok : String → Bool) (τ : String → Option Size),
    (∀ x, ok x = true → τ x = none) → nOK ok bk n = true → n.map τ ρ = n
  | .call op ps ins outs, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, map_all_subst ok τ h ps hn.1.1, map_all_ref bk ρ hρ ok τ h ins hn.1.2,
      map_all_ref bk ρ hρ ok τ h outs hn.2]
  | .seq ns, ok, τ, h, hn => by
    simp only [nOK] at hn
    simp only [Node.map, nOKAll_map ns ok τ h hn]
  | .parallel i n b, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, sOK_subst ok τ h n hn.1,
      nOK_map b _ _ (bind_ok ok τ i h) hn.2]
  | .loop i n b, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, sOK_subst ok τ h n hn.1,
      nOK_map b _ _ (bind_ok ok τ i h) hn.2]
  | .until i m s b, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, sOK_subst ok τ h m hn.1.1, rOK_map bk ρ hρ ok τ h s hn.1.2,
      nOK_map b _ _ (bind_ok ok τ i h) hn.2]
  | .copy d s c, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, rOK_map bk ρ hρ ok τ h d hn.1.1, rOK_map bk ρ hρ ok τ h s hn.1.2,
      sOK_subst ok τ h c hn.2]
  | .select d c a b, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, rOK_map bk ρ hρ ok τ h d hn.1.1.1, rOK_map bk ρ hρ ok τ h c hn.1.1.2,
      rOK_map bk ρ hρ ok τ h a hn.1.2, rOK_map bk ρ hρ ok τ h b hn.2]
  | .gather d buf x, ok, τ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, rOK_map bk ρ hρ ok τ h d hn.1.1, hρ buf hn.1.2,
      rOK_map bk ρ hρ ok τ h x hn.2]
  | .oracle .., _, _, _, hn => by simp [nOK] at hn
  | .invoke .., _, _, _, hn => by simp [nOK] at hn

theorem nOKAll_map : ∀ (ns : List Node) (ok : String → Bool) (τ : String → Option Size),
    (∀ x, ok x = true → τ x = none) → nOKAll ok bk ns = true → Node.mapAll τ ρ ns = ns
  | [], _, _, _, _ => rfl
  | n :: ns, ok, τ, h, hn => by
    simp only [nOKAll, Bool.and_eq_true] at hn
    simp only [Node.mapAll, nOK_map n ok τ h hn.1, nOKAll_map ns ok τ h hn.2]
end

end Fixed

/-! ### A closed node has no `invoke` -/

mutual
theorem nOK_hasInvoke : ∀ (n : Node) (ok bk : String → Bool), nOK ok bk n = true →
    n.hasInvoke = false
  | .call .., _, _, _ => rfl
  | .seq ns, ok, bk, hn => by
    simp only [nOK] at hn
    simp only [Node.hasInvoke, nOKAll_hasInvoke ns ok bk hn]
  | .parallel i n b, ok, bk, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.hasInvoke, nOK_hasInvoke b _ bk hn.2]
  | .loop i n b, ok, bk, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.hasInvoke, nOK_hasInvoke b _ bk hn.2]
  | .until i m s b, ok, bk, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.hasInvoke, nOK_hasInvoke b _ bk hn.2]
  | .copy .., _, _, _ => rfl
  | .select .., _, _, _ => rfl
  | .gather .., _, _, _ => rfl
  | .oracle .., _, _, hn => by simp [nOK] at hn
  | .invoke .., _, _, hn => by simp [nOK] at hn

theorem nOKAll_hasInvoke : ∀ (ns : List Node) (ok bk : String → Bool), nOKAll ok bk ns = true →
    Node.hasInvokeAll ns = false
  | [], _, _, _ => rfl
  | n :: ns, ok, bk, hn => by
    simp only [nOKAll, Bool.and_eq_true] at hn
    simp only [Node.hasInvokeAll, nOK_hasInvoke n ok bk hn.1, nOKAll_hasInvoke ns ok bk hn.2,
      Bool.or_false]
end

/-! ### The substitution of the named sizes closes a node -/

section Close

variable (bk1 bk2 : String → Bool) (ρ : String → String)
  (hρ : ∀ b, bk1 b = true → bk2 (ρ b) = true)

/-- The substitution `σ` replaces each variable satisfying `ok1` by a constant, or leaves it to
`ok2`. -/
def Inv (ok1 : String → Bool) (σ : String → Option Size) (ok2 : String → Bool) : Prop :=
  ∀ x, ok1 x = true → (∃ k, σ x = some (.const k)) ∨ (σ x = none ∧ ok2 x = true)

theorem Inv.bind {ok1 ok2 : String → Bool} {σ : String → Option Size} (h : Inv ok1 σ ok2)
    (i : String) :
    Inv (fun x => x == i || ok1 x) (fun x => if x = i then none else σ x)
      (fun x => x == i || ok2 x) := by
  intro x hx
  by_cases e : x = i
  · right; simp [e]
  · have : ok1 x = true := by simpa [e] using hx
    rcases h x this with ⟨k, hk⟩ | ⟨hn, ho⟩
    · left; exact ⟨k, by simp [e, hk]⟩
    · right; simp [e, hn, ho]

theorem sOK_close {ok1 ok2 : String → Bool} {σ : String → Option Size} (h : Inv ok1 σ ok2) :
    ∀ s : Size, sOK ok1 s = true → sOK ok2 (s.subst σ) = true
  | .const _, _ => rfl
  | .kappa, _ => rfl
  | .var x, hs => by
    rcases h x hs with ⟨k, hk⟩ | ⟨hn, ho⟩
    · simp [Size.subst, hk, sOK]
    · simp [Size.subst, hn, sOK, ho]
  | .add a b, hs => by
    simp only [sOK, Bool.and_eq_true] at hs
    simp only [Size.subst, sOK, sOK_close h a hs.1, sOK_close h b hs.2, Bool.and_self]
  | .mul a b, hs => by
    simp only [sOK, Bool.and_eq_true] at hs
    simp only [Size.subst, sOK, sOK_close h a hs.1, sOK_close h b hs.2, Bool.and_self]
  | .clog2 a, hs => by simp only [sOK] at hs; simp only [Size.subst, sOK, sOK_close h a hs]
  | .pow2 a, hs | .nthRoot _ a, hs => by
    simp only [sOK] at hs
    simp only [Size.subst, sOK, sOK_close h a hs]

theorem foldl_close {ok2 : String → Bool} (σ : String → Option Size) (l : List (String × Size))
    (hl : ∀ t ∈ l, sOK ok2 (t.2.subst σ) = true ∧ ∃ k, σ t.1 = some (.const k)) :
    ∀ b0 : Size, sOK ok2 b0 = true →
      sOK ok2 (l.foldl (fun b (t : String × Size) => .add b (.mul (t.2.subst σ) ((σ t.1).getD 0)))
        b0) = true := by
  induction l with
  | nil => intro b0 h; exact h
  | cons t l ih =>
    intro b0 h
    obtain ⟨h1, k, hk⟩ := hl t List.mem_cons_self
    refine ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')) _ ?_
    simp [sOK, h, h1, hk]

include hρ in
theorem rOK_close {ok1 ok2 : String → Bool} {σ : String → Option Size} (h : Inv ok1 σ ok2)
    (r : Ref) (hr : rOK ok1 bk1 r = true) : rOK ok2 bk2 ((r.subst σ).rename ρ) = true := by
  obtain ⟨buf, base, terms⟩ := r
  simp only [rOK, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hb, hbase⟩, ht⟩ := hr
  simp only [Ref.subst, Ref.rename, Index.subst, rOK, Bool.and_eq_true, List.all_eq_true]
  rw [List.partition_eq_filter_filter]
  refine ⟨⟨hρ buf hb, ?_⟩, ?_⟩
  · refine foldl_close σ _ (fun t htm => ?_) _ (sOK_close h base hbase)
    obtain ⟨htm, hs⟩ := List.mem_filter.mp htm
    refine ⟨sOK_close h t.2 (ht t htm).2, ?_⟩
    rcases h t.1 (ht t htm).1 with hk | ⟨hn, -⟩
    · exact hk
    · simp [hn] at hs
  · intro t htm
    obtain ⟨t', htm', rfl⟩ := List.mem_map.mp htm
    obtain ⟨htm', hs⟩ := List.mem_filter.mp htm'
    refine ⟨?_, sOK_close h t'.2 (ht t' htm').2⟩
    rcases h t'.1 (ht t' htm').1 with ⟨k, hk⟩ | ⟨-, ho⟩
    · simp [hk] at hs
    · exact ho

include hρ in
theorem all_ref_close {ok1 ok2 : String → Bool} {σ : String → Option Size} (h : Inv ok1 σ ok2)
    (rs : List Ref) (hrs : rs.all (rOK ok1 bk1) = true) :
    (rs.map fun r : Ref => (r.subst σ).rename ρ).all (rOK ok2 bk2) = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp_def] at hrs ⊢
  exact fun r hr => rOK_close bk1 bk2 ρ hρ h r (hrs r hr)

theorem all_size_close {ok1 ok2 : String → Bool} {σ : String → Option Size} (h : Inv ok1 σ ok2)
    (ps : List Size) (hps : ps.all (sOK ok1) = true) :
    (ps.map (·.subst σ)).all (sOK ok2) = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp_def] at hps ⊢
  exact fun s hs => sOK_close h s (hps s hs)

include hρ in
mutual
theorem nOK_close : ∀ (n : Node) (ok1 ok2 : String → Bool) (σ : String → Option Size),
    Inv ok1 σ ok2 → nOK ok1 bk1 n = true → nOK ok2 bk2 (n.map σ ρ) = true
  | .call op ps ins outs, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, all_size_close h ps hn.1.1, all_ref_close bk1 bk2 ρ hρ h ins hn.1.2,
      all_ref_close bk1 bk2 ρ hρ h outs hn.2, Bool.and_self]
  | .seq ns, ok1, ok2, σ, h, hn => by
    simp only [nOK] at hn
    simp only [Node.map, nOK, nOKAll_close ns ok1 ok2 σ h hn]
  | .parallel i n b, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, sOK_close h n hn.1, nOK_close b _ _ _ (h.bind i) hn.2, Bool.and_self]
  | .loop i n b, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, sOK_close h n hn.1, nOK_close b _ _ _ (h.bind i) hn.2, Bool.and_self]
  | .until i m s b, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, sOK_close h m hn.1.1, rOK_close bk1 bk2 ρ hρ h s hn.1.2,
      nOK_close b _ _ _ (h.bind i) hn.2, Bool.and_self]
  | .copy d s c, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, rOK_close bk1 bk2 ρ hρ h d hn.1.1, rOK_close bk1 bk2 ρ hρ h s hn.1.2,
      sOK_close h c hn.2, Bool.and_self]
  | .select d c a b, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, rOK_close bk1 bk2 ρ hρ h d hn.1.1.1,
      rOK_close bk1 bk2 ρ hρ h c hn.1.1.2, rOK_close bk1 bk2 ρ hρ h a hn.1.2,
      rOK_close bk1 bk2 ρ hρ h b hn.2, Bool.and_self]
  | .gather d buf x, ok1, ok2, σ, h, hn => by
    simp only [nOK, Bool.and_eq_true] at hn
    simp only [Node.map, nOK, rOK_close bk1 bk2 ρ hρ h d hn.1.1, hρ buf hn.1.2,
      rOK_close bk1 bk2 ρ hρ h x hn.2, Bool.and_self]
  | .oracle .., _, _, _, _, hn => by simp [nOK] at hn
  | .invoke .., _, _, _, _, hn => by simp [nOK] at hn

theorem nOKAll_close : ∀ (ns : List Node) (ok1 ok2 : String → Bool) (σ : String → Option Size),
    Inv ok1 σ ok2 → nOKAll ok1 bk1 ns = true → nOKAll ok2 bk2 (Node.mapAll σ ρ ns) = true
  | [], _, _, _, _, _ => rfl
  | n :: ns, ok1, ok2, σ, h, hn => by
    simp only [nOKAll, Bool.and_eq_true] at hn
    simp only [Node.mapAll, nOKAll, nOK_close n ok1 ok2 σ h hn.1, nOKAll_close ns ok1 ok2 σ h hn.2,
      Bool.and_self]
end

end Close

/-! ### The own algorithms are closed -/

/-- The named sizes of the own code. -/
def ownSizeNames : List String := ownRaw.sizes.map Prod.fst

/-- The check on the own code: the algorithms are closed up to its named sizes. -/
def ownOK : Bool :=
  ["init", "sel", "key", "chal"].all fun alg => match ownRaw.algorithm? alg with
    | some a => nOK (fun x => ownSizeNames.contains x) (fun _ => true) (ownRaw.body a)
    | none => false

set_option maxRecDepth 100000 in
theorem ownOK_eq : ownOK = true := by decide +kernel

/-- The buffers fresh for the adversary's prefix. -/
def freshB : String → Bool := fun b => decide (Fresh ap b)

theorem fresh_r' (y : String) : Fresh ap (rp ++ y) := by
  intro h
  have e : (rp ++ y).toList = 'r' :: '.' :: y.toList := by
    simp only [String.toList_append, rp]; rfl
  rw [e, show ap.toList = ['a'] from rfl] at h
  simp at h

theorem inv_osub (C : Consts) :
    Inv (fun x => ownSizeNames.contains x) (osub C) (fun _ => false) := by
  intro x hx
  left
  refine ⟨C.oenv x, ?_⟩
  have : x ∈ ownRaw.sizes.map Prod.fst := by simpa [ownSizeNames] using hx
  simp [osub, this]

theorem ownNode_ok (C : Consts) (alg : String) (h : alg ∈ ["init", "sel", "key", "chal"]) :
    nOK (fun _ => false) freshB (ownNode C alg) = true := by
  have hk := List.all_eq_true.mp ownOK_eq alg h
  unfold ownNode
  revert hk
  cases ownRaw.algorithm? alg with
  | none => intro hk; simp at hk
  | some a =>
    intro hk
    exact nOK_close (fun _ => true) freshB (rp ++ ·)
      (fun b _ => by simpa [freshB] using fresh_r' b) _ _ _ _ (inv_osub C) hk

/-! ### Prefixed variables -/

theorem sOK_pfx (p : String) : ∀ (ok : String → Bool) (e : Size),
    sOK ok (e.pfx p) = sOK (fun x => ok (p ++ x)) e
  | _, .const _ | _, .kappa | _, .var _ => rfl
  | ok, .add a b | ok, .mul a b => by simp only [Size.pfx, sOK, sOK_pfx p ok a, sOK_pfx p ok b]
  | ok, .clog2 a | ok, .pow2 a | ok, .nthRoot _ a => by simp only [Size.pfx, sOK, sOK_pfx p ok a]

theorem rOK_pfx (p : String) (ok bk : String → Bool) (r : Ref) :
    rOK ok bk (r.pfx p) = rOK (fun x => ok (p ++ x)) bk r := by
  simp only [rOK, Ref.pfx, Index.pfx, sOK_pfx, List.all_map, Function.comp_def]

theorem ok_bind_pfx (p i : String) (ok : String → Bool) :
    (fun x => (p ++ x == p ++ i || ok (p ++ x))) = fun x => (x == i || ok (p ++ x)) := by
  funext x
  congr 1
  by_cases h : x = i
  · simp [h]
  · have : ¬ p ++ x = p ++ i := fun h' => h (String.append_right_inj p |>.mp h')
    simp [h, this]

mutual
theorem nOK_pfx (p : String) (bk : String → Bool) : ∀ (n : Node) (ok : String → Bool),
    nOK ok bk (n.pfx p) = nOK (fun x => ok (p ++ x)) bk n
  | .call _ ps ins outs, ok => by
    simp only [Node.pfx, nOK, List.all_map, Function.comp_def, sOK_pfx, rOK_pfx]
  | .seq ns, ok => by
    simp only [Node.pfx, nOK]
    exact nOKAll_pfx p bk ns ok
  | .parallel i n b, ok => by
    simp only [Node.pfx, nOK, sOK_pfx, nOK_pfx p bk b, ok_bind_pfx]
  | .loop i n b, ok => by
    simp only [Node.pfx, nOK, sOK_pfx, nOK_pfx p bk b, ok_bind_pfx]
  | .until i m st b, ok => by
    simp only [Node.pfx, nOK, sOK_pfx, rOK_pfx, nOK_pfx p bk b, ok_bind_pfx]
  | .copy d st c, ok => by simp only [Node.pfx, nOK, sOK_pfx, rOK_pfx]
  | .select d c a b, ok => by simp only [Node.pfx, nOK, rOK_pfx]
  | .gather d buf x, ok => by simp only [Node.pfx, nOK, rOK_pfx]
  | .oracle .., _ => rfl
  | .invoke .., _ => rfl

theorem nOKAll_pfx (p : String) (bk : String → Bool) : ∀ (ns : List Node) (ok : String → Bool),
    nOKAll ok bk (Node.pfxAll p ns) = nOKAll (fun x => ok (p ++ x)) bk ns
  | [], _ => rfl
  | n :: ns, ok => by simp only [Node.pfxAll, nOKAll, nOK_pfx p bk n ok, nOKAll_pfx p bk ns ok]
end

/-! ### The replacement commutes with substitution -/

section Handle

variable (C : Consts)

theorem ownNode_map (alg : String) (h : alg ∈ ["init", "sel", "key", "chal"])
    {τ : String → Option Size} {ρ : String → String} (hρF : ∀ x, Fresh ap x → ρ x = x) :
    (ownNode C alg).map τ ρ = ownNode C alg :=
  nOK_map freshB ρ (fun b hb => hρF b (by simpa [freshB] using hb)) _ (fun _ => false) τ
    (fun _ h => by simp at h) (ownNode_ok C alg h)

theorem chanAlg_mem (i : ℕ) : chanAlg i ∈ ["init", "sel", "key", "chal"] := by
  unfold chanAlg; split <;> simp

theorem scratch_ok : ∀ b ∈ scratch C, freshB b.name = true ∧ sOK (fun _ => false) b.length = true := by
  intro b hb
  simp only [scratch, List.mem_append, List.mem_filter, List.mem_singleton] at hb
  rcases hb with ⟨hb, -⟩ | rfl
  · simp only [ownBufs, List.mem_map] at hb
    obtain ⟨b0, -, rfl⟩ := hb
    exact ⟨by simpa [freshB] using fresh_r' _, rfl⟩
  · exact ⟨decide_eq_true (fresh_r' "l"), rfl⟩

theorem fr_ok (b : String) (hb : Fresh ap b) : rOK (fun _ => false) freshB (fr b) = true := by
  simp [rOK, fr, freshB, hb]; rfl

theorem clear1_ok : nOK (fun _ => false) freshB (clear1 C) = true := by
  simp only [clear1, nOK, nOKAll_eq, List.all_map, List.all_eq_true, Function.comp_def]
  intro b hb
  obtain ⟨h1, h2⟩ := scratch_ok C b (List.mem_filter.mp hb).1
  simp only [nOK, Bool.and_eq_true]
  refine ⟨⟨fr_ok b.name (by simpa [freshB] using h1), fr_ok "r.Z" (fresh_r' "Z")⟩, h2⟩

theorem clear2_ok : nOK (fun _ => false) freshB (clear2 C) = true := by
  simp only [clear2, nOK, nOKAll_eq, List.all_map, List.all_eq_true, Function.comp_def]
  intro b hb
  obtain ⟨h1, h2⟩ := scratch_ok C b (List.mem_filter.mp hb).1
  simp only [nOK, Bool.and_eq_true]
  refine ⟨⟨fr_ok b.name (by simpa [freshB] using h1), fr_ok "r.Z" (fresh_r' "Z")⟩, h2⟩

/-- The own part of `handle`: the own algorithm of a channel and `clear1`, variables prefixed. -/
theorem ownPart_ok (q : String) (i : ℕ) :
    nOK (fun _ => false) freshB (Node.pfx q (.seq [ownNode C (chanAlg i), clear1 C])) = true := by
  rw [nOK_pfx]
  simp only [nOK, nOKAll, ownNode_ok C _ (chanAlg_mem i), clear1_ok C, Bool.and_self]

theorem closed_map {n : Node} (hn : nOK (fun _ => false) freshB n = true)
    {τ : String → Option Size} {ρ : String → String} (hρF : ∀ x, Fresh ap x → ρ x = x) :
    n.map τ ρ = n :=
  nOK_map freshB ρ (fun b hb => hρF b (by simpa [freshB] using hb)) n (fun _ => false) τ
    (fun _ h => by simp at h) hn

theorem fr_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (hb : Fresh ap b) :
    ((fr b).subst τ).rename ρ = fr b :=
  rOK_map freshB ρ (fun b hb => hρF b (by simpa [freshB] using hb)) (fun _ => false) τ
    (fun _ h => by simp at h) (fr b) (fr_ok b hb)

theorem readQuery_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (ins : List (Ref × Size × Size)) :
    (readQuery C ins).map τ ρ = readQuery C (ins.map (trip τ ρ)) := by
  have hk := fr_map (τ := τ) hρF "r.ql" (fresh_r' "ql")
  have hq := fr_map (τ := τ) hρF "r.q" (fresh_r' "q")
  unfold readQuery
  simp only [Node.map, mapAll_eq_map, List.map_append, List.map_map, ← List.map_drop]
  congr 1
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left fun ⟨r, c, w⟩ _ => ?_
    simp [Node.map, trip, hk, hq, Size.subst]
  · rcases ins with _ | ⟨⟨r, c, w⟩, _ | ⟨⟨r', c', w'⟩, rest⟩⟩ <;>
      simp [Node.map, trip, hk, hq, Size.subst]

theorem writeAnswer_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ)
    (k : Ref) (hy : (y.subst τ).rename ρ = y) (hk : (k.subst τ).rename ρ = k) :
    (writeAnswer C outs y len k).map τ ρ = writeAnswer C (outs.map (trip τ ρ)) y len k := by
  have hl := fr_map (τ := τ) hρF "r.l" (fresh_r' "l")
  cases outs with
  | nil => rfl
  | cons t rest =>
    obtain ⟨r, c, w⟩ := t
    simp only [writeAnswer, Node.map, mapAll_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp [trip, hy, hk, hl, Size.subst]
    · refine List.map_congr_left fun ⟨r, c, w⟩ _ => ?_
      simp [Node.map, trip, hl, Size.subst]

theorem handle_commutes (q : String) : RCommutes (handle C q) := by
  intro o ins outs τ ρ hρF
  unfold handle
  cases o.toNat? with
  | none => simp [Node.map]
  | some i =>
    simp only
    split_ifs
    · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, readQuery_map C hρF,
        closed_map (ownPart_ok C q i) hρF, closed_map (clear2_ok C) hρF,
        writeAnswer_map C hρF _ _ _ _ (fr_map hρF "r.ans" (fresh_r' "ans"))
          (fr_map hρF "r.al" (fresh_r' "al"))]
    · simp [Node.map]

theorem readQuery_hasInvoke (ins : List (Ref × Size × Size)) :
    (readQuery C ins).hasInvoke = false := by
  unfold readQuery
  simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_append, List.any_map, Bool.or_eq_false_iff,
    List.any_eq_false]
  refine ⟨fun ⟨r, c, w⟩ _ => by simp [Node.hasInvoke], ?_⟩
  split <;> simp [Node.hasInvoke]

theorem writeAnswer_hasInvoke (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ) (k : Ref) :
    (writeAnswer C outs y len k).hasInvoke = false := by
  unfold writeAnswer
  split
  · rfl
  · simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_cons, List.any_map, Bool.or_eq_false_iff,
      List.any_eq_false]
    exact ⟨trivial, fun ⟨r, c, w⟩ _ => by simp [Node.hasInvoke]⟩

theorem handle_hasInvoke (q o : String) (ins outs : List (Ref × Size × Size)) :
    (handle C q o ins outs).hasInvoke = false := by
  unfold handle
  cases o.toNat? with
  | none => rfl
  | some i =>
    simp only
    split_ifs
    · simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_cons, List.any_nil,
        readQuery_hasInvoke, writeAnswer_hasInvoke, Bool.false_or, Bool.or_false,
        nOK_hasInvoke _ _ _ (ownPart_ok C q i), nOK_hasInvoke _ _ _ (clear2_ok C)]
    · rfl

theorem handle_inline (q o : String) (ins outs : List (Ref × Size × Size)) (subs : List Subcircuit) :
    (handle C q o ins outs).inline subs = handle C q o ins outs :=
  inline_of_hasInvoke' subs _ (handle_hasInvoke C q o ins outs)

end Handle

/-! ### The body of `main` -/

theorem setup_hasInvoke (C : Consts) (A : Implementation) (ins : List String) : (setup C A ins).hasInvoke = false := by
  simp only [setup, Node.hasInvoke, hasInvokeAll_eq, List.any_append, List.any_cons, List.any_nil,
    nOK_hasInvoke _ _ _ (ownNode_ok C "init" (by simp)), Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro n hn
    simp only [inputBits, List.mem_filterMap] at hn
    obtain ⟨⟨b, i⟩, -, hb⟩ := hn
    by_cases hbb : b = true
    · simp only [hbb, ite_true, Option.some.injEq] at hb; subst hb; simp [Node.hasInvoke]
    · simp [hbb] at hb
  · intro n hn
    simp only [fillInputs] at hn
    split at hn
    · simp at hn
    · simp only [List.mem_cons, List.mem_map] at hn
      rcases hn with rfl | ⟨_, -, rfl⟩ <;> simp [Node.hasInvoke]

theorem selCheck_hasInvoke : selCheck.hasInvoke = false := rfl

/-- **The body of the reduction**: the setup, the transformed expanded body of the adversary's
algorithm, and the selection check. -/
theorem body_rcircuit (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) :
    (rcircuit C A kA a).body (mainAlg C A kA a) =
      .seq [setup C A a.inputs, top A (handle C (opre A)) (A.body a),
        selCheck] :=
  body_host A (rcircuit C A kA a) (handle C (opre A)) (handle_commutes C (opre A))
    (handle_inline C (opre A)) rfl
    (mainAlg C A kA a) [setup C A a.inputs] [selCheck] a.body rfl
    (by simp [setup_hasInvoke]) (by simp [selCheck_hasInvoke])

end Body

end AdvancedCryptography.ExpLUT.Red

end
