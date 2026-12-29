import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Circuit
import SigabaNeoStd.Circuit.OracleXf.Expand

/-!
# Expanding the reduction's circuit

The body of the reduction's algorithm, with the transformed subcircuits expanded, is `setup`
followed by the transformation of the expanded body of the adversary's algorithm
(`Red.body_rcircuit`): expanding commutes with `Node.xf`.

* `xf_map`: substituting the arguments of a transformed subcircuit into its transformed body is
  transforming the instantiated body. The width parameters `wb`, `wl` and the buffer prefix `ap`
  never meet a name of `A`, which is shorter than `pre A`.
* `inline_top`, `expand_top`: inlining, and so expanding, commutes with `top`.
-/

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit

/-! ### The handler commutes with substitution and has no `invoke` -/

section Handle

variable (C : Consts) (j : String)

theorem fr_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (hb : Fresh ap b) :
    ((fr b).subst τ).rename ρ = fr b := by
  simp [fr, Ref.subst, Ref.rename, Index.subst, hρF b hb]
  rfl

theorem frc_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (k : ℕ) (hb : Fresh ap b) :
    ((frc b k).subst τ).rename ρ = frc b k := by
  simp [frc, Ref.subst, Ref.rename, Index.subst, hρF b hb, Size.subst]

theorem frj_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (k : ℕ) (hb : Fresh ap b) :
    ((frj b j k).subst (fun x => if x = j then none else τ x)).rename ρ = frj b j k := by
  simp [frj, Ref.subst, Ref.rename, Index.subst, hρF b hb, Size.subst]
  rfl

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

theorem handle_hasInvoke (o : String) (ins outs : List (Ref × Size × Size)) :
    (handle C j o ins outs).hasInvoke = false := by
  unfold handle
  cases o.toNat? with
  | none => rfl
  | some i =>
    simp only
    split_ifs
    · simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_cons, List.any_nil,
        readQuery_hasInvoke, Bool.false_or, Bool.or_false, Bool.or_eq_false_iff]
      constructor
      · unfold answer
        split <;> simp [Node.hasInvoke, hasInvokeAll_eq, writeAnswer_hasInvoke, lookup, challenge]
      · simp [clear, Node.hasInvoke, hasInvokeAll_eq, scratch]
    · rfl

theorem readQuery_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (ins : List (Ref × Size × Size)) :
    (readQuery C ins).map τ ρ = readQuery C (ins.map (trip τ ρ)) := by
  have hk := fr_map (τ := τ) hρF "r.k" (by decide)
  have hq := fr_map (τ := τ) hρF "r.q" (by decide)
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
  have hl := fr_map (τ := τ) hρF "r.l" (by decide)
  cases outs with
  | nil => rfl
  | cons t rest =>
    obtain ⟨r, c, w⟩ := t
    simp only [writeAnswer, Node.map, mapAll_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp [trip, hy, hk, hl, Size.subst]
    · refine List.map_congr_left fun ⟨r, c, w⟩ _ => ?_
      simp [Node.map, trip, hl, Size.subst]

theorem lookup_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (lookup C j).map τ ρ = lookup C j := by
  simp (disch := decide) [lookup, Node.map, mapAll_eq_map, fr_map hρF, frj_map j hρF, Size.subst]

theorem challenge_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (challenge C).map τ ρ = challenge C := by
  simp (disch := decide) [challenge, Node.map, mapAll_eq_map, fr_map hρF, frc_map hρF,
    Size.subst]

theorem clear_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (clear C).map τ ρ = clear C := by
  simp (disch := decide) [clear, scratch, cbuf, Node.map, mapAll_eq_map, fr_map hρF, Size.subst]

theorem answer_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (i : ℕ) (outs : List (Ref × Size × Size)) :
    (answer C j i outs).map τ ρ = answer C j i (outs.map (trip τ ρ)) := by
  have h := fun b (hb : Fresh ap b) => fr_map (τ := τ) hρF b hb
  unfold answer
  split
  · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, lookup_map C j hρF,
      writeAnswer_map C hρF _ _ _ _ (h "r.a" (by decide)) (h "r.Vn" (by decide))]
  · exact writeAnswer_map C hρF _ _ _ _ (h _ (by decide)) (h _ (by decide))
  · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, challenge_map C hρF,
      writeAnswer_map C hρF _ _ _ _ (h "r.a" (by decide)) (h "r.al" (by decide))]
  · exact writeAnswer_map C hρF _ _ _ _ (h _ (by decide)) (h _ (by decide))

theorem handle_commutes : RCommutes (handle C j) := by
  intro o ins outs τ ρ hρF
  unfold handle
  cases o.toNat? with
  | none => simp [Node.map]
  | some i =>
    simp only
    split_ifs
    · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, readQuery_map C hρF,
        answer_map C j hρF, clear_map C hρF]
    · simp [Node.map]

theorem handle_inline (o : String) (ins outs : List (Ref × Size × Size)) (subs : List Subcircuit) :
    (handle C j o ins outs).inline subs = handle C j o ins outs :=
  inline_of_hasInvoke' subs _ (handle_hasInvoke C j o ins outs)

end Handle

theorem setup_hasInvoke (C : Consts) (A : Implementation) (j : String) (ins : List String) :
    (setup C A j ins).hasInvoke = false := by
  simp only [setup, Node.hasInvoke, hasInvokeAll_eq, List.any_append]
  simp only [fillInputs]
  split <;> simp [Node.hasInvoke]

/-! ### The body of the reduction -/

theorem body_rcircuit (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (_ha : a ∈ A.algorithms) :
    (rcircuit C A kA a).body (mainAlg C A kA a) =
      .seq [setup C A (jv A) a.inputs,
        top A (handle C (jv A)) (A.body a)] := by
  simp only [Implementation.body, rcircuit, mainAlg, Node.expand_seq, List.map_cons, List.map_nil,
    Node.expand_of_hasInvoke (setup_hasInvoke ..),
    expand_top A _ (handle_commutes C (jv A)) (handle_inline C (jv A))]

end SigabaNeo.Lattices.PKE.Regev.Red
