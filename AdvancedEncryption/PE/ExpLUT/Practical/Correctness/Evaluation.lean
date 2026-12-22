import PE.ExpLUT.Practical.Correctness.Lookup
import PE.ExpLUT.Practical.FiniteEvaluation

/-! Invariant of the actual multi-query evaluation. A prefix follows the
branching program's state in exponent form. The very last lookup returns
the state as a scalar. No ciphertext row witnesses are supplied. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def transition (F : FinitePE.BP p) (x : Attr p) (z : ℕ) (i : Fin F.depth) :=
  F.lookup i (z + p.w * (x (F.read i)).val)

def layer (K : PK p) (C : CT p) (F : FinitePE.BP p) (A : Pair p) (i : Fin F.depth) : Pair p :=
  let B := multiply K C (F.read i) A
  let Y := fun e : Fin p.W => route K C B e
  (fun r j => ∑ e, product p (Y e).1 (FinitePE.lut F i e) r j,
   fun j => ∑ e, product p (fun _ => (Y e).2) (FinitePE.lut F i e) 0 j)

def layerBound (p : Params) (L : ℕ) := p.W * grow p (routeBound p (mulBound p L))

theorem transition_bounds (h : p.AlgOK) (F : FinitePE.BP p) (x : Attr p) (z : ℕ)
    (hz : z < p.w) (i : Fin F.depth) :
    z + p.w * (x (F.read i)).val < p.W ∧ transition F x z i < p.w := by
  have hn : z + p.w * (x (F.read i)).val < p.W := by
    rw [(base_size h).2.2, Nat.mul_comm p.w, Nat.add_comm, Nat.mul_comm p.w]
    exact flat_lt (x (F.read i)).isLt hz
  refine ⟨hn, ?_⟩
  rw [transition, FinitePE.BP.lookup, dite_eq_left hn]
  exact Fin.isLt _

theorem layer_error (H : Fits p) (K : PK p) (C : CT p) (F : FinitePE.BP p) (A : Pair p)
    (i : Fin F.depth) (s : RingOf p) (u : ℕ) (hu : u < p.W) (j : ℕ) :
    let Y := fun e : Fin p.W => route K C (multiply K C (F.read i) A) e
    error p (layer K C F A i) s s (codeValue F i u) j =
      ∑ e : Fin p.W, (pol (product p (fun _ => (Y e).2) (FinitePE.lut F i e) 0 j) -
        form p s (product p (Y e).1 (FinitePE.lut F i e)) j +
        aut p.n (group p e) (monoX p.n ^ u) * form p s (FinitePE.lut F i e) j) := by
  dsimp only
  rw [error, ← lookup_eq H F i hu, Finset.sum_mul]
  simp only [layer, form, pol_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := lut_form F i s e j
  unfold form at h
  rw [h]
  ring

theorem layer_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (F : FinitePE.BP p) (A : Pair p) (i : Fin F.depth) (z L : ℕ) (hz : z < p.w)
    (ha : Encoded p A (S p s) (S p s) (monoX p.n ^ z) L) :
    Encoded p (layer K (encrypt K x b s E) F A i) (S p s) (S p s)
      (codeValue F i (z + p.w * (x (F.read i)).val)) (layerBound p L) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  intro j _
  rw [layer_error H _ _ _ _ _ _ _ (transition_bounds H.alg F x z hz i).1]
  have hB := input_mul H K x b s E hs he (F.read i) A z L ha
  refine (sum_bound (ι := Fin p.W) _ (B := grow p (routeBound p (mulBound p L)))
    (fun e => ?_)).trans_eq (by rw [Fintype.card_fin]; rfl)
  exact product_bound H.alg (route_enc H K x b s E hs he _ e _ _ hB) _ j

def prefixFold {α : Type} {n : ℕ} (f : α → Fin n → α) (a : α) (r : ℕ) : α :=
  (List.range r).foldl (fun u i => if h : i < n then f u ⟨i,h⟩ else u) a

theorem prefix_succ {α : Type} {n : ℕ} (f : α → Fin n → α) (a : α)
    {t : ℕ} (ht : t < n) : prefixFold f a (t+1) = f (prefixFold f a t) ⟨t,ht⟩ := by
  rw [prefixFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    dite_eq_left ht]
  rfl

theorem prefix_full {α : Type} {n : ℕ} (f : α → Fin n → α) (a : α) :
    prefixFold f a n = (List.finRange n).foldl f a := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [prefixFold, ← e, List.foldl_map]
  simp

def running (p : Params) (d t z : ℕ) : RingOf p :=
  if t = d then (z : RingOf p) else monoX p.n ^ z

theorem prefix_invariant (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (F : FinitePE.BP p) (t : ℕ) (ht : t ≤ F.depth) :
    let C := encrypt K x b s E
    let z := prefixFold (transition F x) 0 t
    z < p.w ∧ Encoded p (prefixFold (layer K C F) ((toPublic K).init,atD C.2.2.1) t)
      (S p s) (S p s) (running p F.depth t z) ((layerBound p)^[t] p.errorCutoff) := by
  dsimp only
  induction t with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,_,hw,_⟩ := H.alg
    rw [running, ite_eq_right (Nat.ne_of_lt F.positive), Function.iterate_zero_apply]
    refine ⟨hw, ?_⟩
    simpa only [prefixFold, List.range_zero, List.foldl_nil, pow_zero] using init_enc K x b s E he
  | succ t ih =>
    have hl : t < F.depth := ht
    obtain ⟨hz,ha⟩ := ih hl.le
    rw [running, ite_eq_right hl.ne] at ha
    rw [prefix_succ _ _ hl, prefix_succ _ _ hl, Function.iterate_succ_apply']
    exact ⟨(transition_bounds H.alg F x _ hz _).2, layer_enc H K x b s E hs he F _ _ _ _ hz ha⟩

theorem layer_ge (H : Fits p) (L : ℕ) : L ≤ layerBound p L := by
  have hx (r : ℕ) : L ≤ (switchBound p)^[r] (mulBound p L) := by
    induction r with
    | zero =>
      rw [Function.iterate_zero_apply]
      exact (grow_ge H L).trans (by unfold mulBound; omega)
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (switch_ge H _)
  exact (hx p.r).trans ((grow_ge H _).trans (Nat.le_mul_of_pos_left _ (W_pos H.alg)))

def evalBound (p : Params) := (layerBound p)^[p.tMax] p.errorCutoff

theorem evaluate_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E) (F : FinitePE.BP p) :
    Encoded p (evaluate K (encrypt K x b s E) F) (S p s) (S p s)
      (F.result x : RingOf p) (evalBound p) := by
  have hv := (prefix_invariant H K x b s E hs he F F.depth le_rfl).2
  rw [running, ite_eq_left rfl, prefix_full, prefix_full] at hv
  intro j hj
  refine (hv j hj).trans ?_
  unfold evalBound
  have hm : Monotone (fun t => (layerBound p)^[t] p.errorCutoff) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [Function.iterate_succ_apply']
    exact layer_ge H _
  exact hm F.bound

#print axioms layer_error
#print axioms layer_enc
#print axioms evaluate_enc
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
