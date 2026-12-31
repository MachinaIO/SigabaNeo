import PE.ExpLUT.ReductionAssembleClosed
import SigabaNeoStd.Circuit.OracleXf.Cost

/-!
# The handler's references

Prefixing protects every own reference from every surrounding adversary loop. Each adversary
reference occurs just once in the read or write, so the replacement preserves round charges.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

theorem vars_pfx (q : String) :
    ∀ e : Size, (e.pfx q).vars = e.vars.map (q ++ ·)
  | .const _ | .kappa | .var _ => rfl
  | .add a b | .mul a b => by
    simp only [Size.pfx, Size.vars, List.map_append, vars_pfx q a, vars_pfx q b]
  | .clog2 a | .pow2 a | .nthRoot _ a => vars_pfx q a

mutual
theorem refs_pfx (q : String) : ∀ n : Node, (n.pfx q).refs = n.refs.map (Ref.pfx q)
  | .call .. => by simp [Node.pfx, Node.refs]
  | .seq ns => refsAll_pfx q ns
  | .loop _ _ b | .parallel _ _ b => refs_pfx q b
  | .until _ _ s b => by simp [Node.pfx, Node.refs, refs_pfx q b]
  | .oracle .. => by simp [Node.pfx, Node.refs, Function.comp_def]
  | .copy .. | .select .. | .gather .. | .invoke .. => rfl

theorem refsAll_pfx (q : String) :
    ∀ ns : List Node, Node.refsAll (Node.pfxAll q ns) = (Node.refsAll ns).map (Ref.pfx q)
  | [] => rfl
  | n :: ns => by
    simp only [Node.refsAll, Node.pfxAll, List.map_append, refs_pfx q n, refsAll_pfx q ns]
end

theorem term_pfx (A H : Implementation) {i : String} (hi : OracleXf.Short A i) (k : ℕ)
    (env : String → ℕ) (r : Ref) : termE H i k env (r.pfx (opre A)) = 0 := by
  have hn (x : String) : opre A ++ x ≠ i := by
    intro e
    have := congrArg String.length e
    simp only [opre, String.length_append] at this
    unfold OracleXf.Short at hi
    omega
  have hs (s : Size) : i ∉ (s.pfx (opre A)).vars := by
    rw [vars_pfx]
    exact fun h ↦ by obtain ⟨x, -, he⟩ := List.mem_map.mp h; exact hn x he
  refine termE_fresh _ _ _ _ _ (hs r.idx.base) ?_
  intro t ht
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp ht
  exact ⟨hn t.1, hs t.2⟩

theorem refs_prefixed_zero (A H : Implementation) {i : String} (hi : OracleXf.Short A i)
    (k : ℕ)
    (env : String → ℕ) (n : Node) :
    ((n.pfx (opre A)).refs.map (termE H i k env)).sum = 0 := by
  rw [refs_pfx, List.map_map]
  simp [Function.comp_def, term_pfx A H hi]

variable (C : Consts) (f : Ref → ℕ) (h0 : ∀ b, f (fr b) = 0)
include h0 in
theorem refs_read (ins : List (Ref × Size × Size)) :
    ((readQuery C ins).refs.map f).sum = (ins.map fun t ↦ f t.1).sum := by
  have hrest (rest : List (Ref × Size × Size)) :
      (((rest.map fun t ↦ Node.call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L, cs C.W]
        [t.1, fr "r.ql"] [fr "r.q", fr "r.ql"]).flatMap Node.refs).map f).sum =
        (rest.map fun t ↦ f t.1).sum := by
    induction rest with
    | nil => simp
    | cons t rest ih => simp [Node.refs, ih, h0]
  match ins with
  | [] => simp [readQuery, Node.refs, refsAll_eq]
  | [t] => simp [readQuery, Node.refs, refsAll_eq, h0]
  | t :: t' :: rest =>
    have := hrest rest
    simp only [readQuery, Node.refs, refsAll_eq, List.drop, List.flatMap_append,
      List.map_append, List.sum_append] at this ⊢
    rw [this]
    simp [Node.refs, h0]
    omega

include h0 in
theorem refs_write (outs : List (Ref × Size × Size)) :
    ((writeAnswer C outs (fr "r.ans") C.Lans (fr "r.al")).refs.map f).sum =
      (outs.map fun t ↦ f t.1).sum := by
  match outs with
  | [] => simp [writeAnswer, Node.refs, refsAll_eq]
  | t :: rest =>
    have hrest : (((rest.map fun t ↦ Node.call oLR [t.2.1, t.2.2, cs C.W]
        [fr "r.l"] [t.1]).flatMap Node.refs).map f).sum = (rest.map fun t ↦ f t.1).sum := by
      induction rest with
      | nil => simp
      | cons t rest ih => simp [Node.refs, ih, h0]
    simp only [writeAnswer, Node.refs, refsAll_eq, List.flatMap_cons, List.map_append,
      List.sum_append] at hrest ⊢
    rw [hrest]
    simp [h0]

include h0 in
theorem refs_clear : ((clear2 C).refs.map f).sum = 0 := by
  unfold clear2
  generalize (scratch C).filter _ = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Node.refs, Node.refsAll, List.map_cons, List.map_append, List.sum_append,
      List.map_nil, List.sum_cons, List.sum_nil, h0] at ih ⊢
    omega

theorem refs_ok (A H : Implementation) :
    RefsOK (handle C (opre A)) H (OracleXf.Short A) := by
  intro i hi k env o ins outs
  have hz : ∀ b, termE H i k env (fr b) = 0 :=
    fun b ↦ termE_own _ _ _ _ _ rfl (fun _ h ↦ by cases h)
  unfold handle
  split
  · split
    · rename_i j _ _
      have hq := refs_read C _ hz ins
      have ha := refs_write C _ hz outs
      have hp := refs_prefixed_zero A H hi k env (.seq [ownNode C (chanAlg j), clear1 C])
      have hc := refs_clear C _ hz
      simp only [Node.refs, Node.refsAll, List.map_append, List.sum_append, List.map_nil,
        List.sum_nil, hq, hp, ha, hc, Nat.zero_add, Nat.add_zero, le_refl]
    · simp [Node.refs]
  · simp [Node.refs]

/-! ### The empty variable prefix in the setup -/

theorem size_empty : ∀ s : Size, s.pfx "" = s
  | .const _ | .kappa => rfl
  | .var _ => by simp [Size.pfx]
  | .add a b | .mul a b => by simp [Size.pfx, size_empty a, size_empty b]
  | .clog2 a | .pow2 a | .nthRoot _ a => by simp [Size.pfx, size_empty a]

theorem ref_empty (r : Ref) : r.pfx "" = r := by
  obtain ⟨b, e, ts⟩ := r
  simp [Ref.pfx, Index.pfx, size_empty]

mutual
theorem node_empty : ∀ n : Node, n.pfx "" = n
  | .call .. | .invoke .. => by
    simp [Node.pfx, show Size.pfx "" = id from funext size_empty,
      show Ref.pfx "" = id from funext ref_empty]
  | .copy .. | .select .. | .gather .. | .oracle .. => by
    simp [Node.pfx, size_empty, ref_empty]
  | .loop _ _ b | .parallel _ _ b | .until _ _ _ b => by
    simp [Node.pfx, size_empty, ref_empty, node_empty b]
  | .seq ns => by simp only [Node.pfx, nodes_empty ns]

theorem nodes_empty : ∀ ns : List Node, Node.pfxAll "" ns = ns
  | [] => rfl
  | n :: ns => by simp [Node.pfxAll, node_empty n, nodes_empty ns]
end

end AdvancedCryptography.ExpLUT.Red.Cost
