import PE.ExpLUT.Practical.Correctness.Symbols

/-! Each nonzero radix digit rotates the pair, applies a compact
multiplication and switches back using its own helper. A zero digit
preserves the previous state. The bound covers both paths. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def rotate (p : Params) (k : ℕ) (A : Pair p) : Pair p :=
  (fun r j => autCoeffs p.n k (A.1 r j), fun j => autCoeffs p.n k (A.2 j))

theorem rotate_enc (h : p.AlgOK) (e : ℕ) {A : Pair p} {s z μ : RingOf p} {L : ℕ}
    (hA : Encoded p A s z μ L) :
    Encoded p (rotate p (group p e) A) (aut p.n (group p e) s) (aut p.n (group p e) z)
      (aut p.n (group p e) μ) L := by
  intro j hj
  have ho := GeneratedKey.group_odd h e
  have hx := hA j hj
  rw [← cnorm_aut (Extension.group_coprime h e)] at hx
  simpa only [error, form, rotate, pol_aut, act_sub ho, aut_add, aut_mul ho, act_msg ho] using hx

def post (K : PK p) (C : CT p) (k : ℕ) (T : Pair p) : Pair p :=
  (product p ((toPublic K).H k) T.1,
    fun j => T.2 j + product p (fun _ l => atD C.2.2.2.1 (base p k l)) T.1 0 j)

theorem post_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (he : Fresh E) {k : ℕ} (hk : k ∈ p.helperIndices)
    (T : Pair p) (μ : RingOf p) (L : ℕ)
    (ht : Encoded p T (aut p.n k (S p s)) (S p s) μ L) :
    Encoded p (post K (encrypt K x b s E) k T) (S p s) (S p s) μ
      (L + grow p p.errorCutoff) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  intro j hj
  have hu := product_bound H.alg (helper_enc K x b s E he hk) T.1 j
  refine le_trans (le_of_eq (congrArg cnorm ?_))
    ((cnorm_add_le _ _).trans (Nat.add_le_add (ht j hj) hu))
  simp only [post, error, pol_add, helperPair, one_mul]
  ring

def switchBound (p : Params) (L : ℕ) := mulBound p L + grow p p.errorCutoff

def step (K : PK p) (C : CT p) (e : ℕ) (A : Pair p) (t : ℕ) : Pair p :=
  let d := e / p.B^t % p.B
  let k := group p (d*p.B^t)
  if d = 0 then A else post K C k (multiply K C (slot p t d) (rotate p k A))

theorem switch_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (A : Pair p) (t d u L : ℕ) (ht : t < p.r) (hd : d < p.B) (hn : d ≠ 0)
    (hA : Encoded p A (S p s) (S p s) (monoX p.n ^ u) L) :
    let C := encrypt K x b s E
    let k := group p (d*p.B^t)
    Encoded p (post K C k (multiply K C (slot p t d) (rotate p k A)))
      (S p s) (S p s) (aut p.n k (monoX p.n ^ u)) (switchBound p L) := by
  obtain ⟨ha,h₁,h₂,hm⟩ := slot_spec ht hd hn
  have heq : mask p (slot p t d) = group p (d*p.B^t) := by
    rw [mask, ite_eq_right (Nat.not_lt.mpr ha), h₂]
  have hr := rotate_enc H.alg (d*p.B^t) hA
  rw [aut_monoX_pow (GeneratedKey.group_odd H.alg _)] at hr
  have hh := multiply_enc H K x b s E hs he h₁ (rotate p (group p (d*p.B^t)) A)
    (S p s) 1 (group p (d*p.B^t)*u) L (by rw [heq]; exact hr)
    (switch_symbol H.alg K x b s E he ha (h₂.symm ▸ hm))
  rw [heq, mul_one, ← aut_monoX_pow (GeneratedKey.group_odd H.alg _)] at hh
  exact post_enc H K x b s E he (helper_mem hm).1 _ _ _ hh

theorem grow_ge (H : Fits p) (L : ℕ) : L ≤ grow p L := by
  have hb : 0 < p.betaG/2 := by
    rw [H.alg.2.2.2.2.1]
    have h : 2^1 ≤ 2^p.baseBits := Nat.pow_le_pow_right (by decide) H.alg.2.2.1
    omega
  exact le_trans (Nat.le_mul_of_pos_left _ H.hn)
    ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_left _ (m_pos H.alg)))

theorem switch_ge (H : Fits p) (L : ℕ) : L ≤ switchBound p L := by
  have := grow_ge H L
  unfold switchBound mulBound
  omega

theorem route_prefix (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (A : Pair p) (e u L : ℕ) (hA : Encoded p A (S p s) (S p s) (monoX p.n ^ u) L)
    (r : ℕ) (hr : r ≤ p.r) :
    Encoded p ((List.range r).foldl (step K (encrypt K x b s E) e) A) (S p s) (S p s)
      (aut p.n (group p (e % p.B^r)) (monoX p.n ^ u)) ((switchBound p)^[r] L) := by
  induction r with
  | zero => simpa only [pow_zero, Nat.mod_one, group_zero H.alg, aut_one,
      Function.iterate_zero_apply, List.range_zero, List.foldl_nil] using hA
  | succ t ih =>
    have hT := ih (by omega)
    let d := e / p.B^t % p.B
    have hd : d < p.B := Nat.mod_lt _ (by have := base_size H.alg; omega)
    have heq : e % p.B^(t+1) = d*p.B^t + e%p.B^t := by
      rw [pow_succ, Nat.mod_mul, Nat.add_comm, Nat.mul_comm (p.B^t)]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply', heq]
    by_cases hn : d = 0
    · rw [hn, zero_mul, zero_add, step, ite_eq_left hn]
      exact fun j hj => (hT j hj).trans (switch_ge H _)
    · rw [step, ite_eq_right hn, ← group_composed H.alg]
      rw [aut_monoX_pow (GeneratedKey.group_odd H.alg (e % p.B^t))] at hT ⊢
      exact switch_enc H K x b s E hs he _ t d _ _ hr hd hn hT

def routeBound (p : Params) (L : ℕ) := (switchBound p)^[p.r] L

theorem route_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (A : Pair p) (e : Fin p.W) (u L : ℕ)
    (hA : Encoded p A (S p s) (S p s) (monoX p.n ^ u) L) :
    Encoded p (route K (encrypt K x b s E) A e) (S p s) (S p s)
      (aut p.n (group p e) (monoX p.n ^ u)) (routeBound p L) := by
  have hv := route_prefix H K x b s E hs he A e u L hA p.r le_rfl
  rw [← (base_size H.alg).2.1, Nat.mod_eq_of_lt e.isLt] at hv
  exact hv

#print axioms switch_enc
#print axioms route_prefix
#print axioms route_enc
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
