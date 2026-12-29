import PE.ExpLUT.RunTensor
import PE.ExpLUT.RunEncSchoolbook

/-!
# Products with a short factor in the key generation

Runs of the nodes `ShortDot.shortProd`, `dotRowS` and `tensorRowsS` of `PE.ExpLUT.RunStepBody`:
`x · y` for a ring `y` with centred coefficients of size at most `16`, by a schoolbook product of
`K`-bit words (`ShortMul`, `WordAdd`, `WordSub`) in the scratch buffer `Ak`.

* `Short.plus_raw`, `minus_raw`, `times_raw`: the word Components on raw words below `2^K` (including the
  second representative `2^K − 1` of zero).
* `wordCall`: one word operation in a store.
* `runShortProd`: `Ak[0, N) = x · y`, every other buffer unchanged (the generic lemma).
* `runDotRowS`, `runDotsS`, `runS`, `writeResultS`: the contracts of `Tensor.runDotRow`,
  `runDots`, `run` and `writeResult` for the short tensor rows, given that `VA` is short.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.Short

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith SigabaNeo.Lattices

section Raw
variable {K : ℕ}

/-- `adjust` on a raw word at most `2^K − 1`. -/
theorem cast_adjust_raw [NeZero (modQ K)] {y : ℕ} (hy : y ≤ modQ K) (b : Bool) :
    (adjust K y b : ZMod (modQ K)) = if b then -(y : ZMod (modQ K)) else y := by
  cases b
  · rfl
  · change ((modQ K - y : ℕ) : ZMod (modQ K)) = -(y : ZMod (modQ K))
    rw [Nat.cast_sub hy, ZMod.natCast_self, zero_sub]

theorem magnitude_raw (hk : 0 < K) {x : ℕ} (hx : x ≤ modQ K) :
    haveI : NeZero (modQ K) := ⟨(modulus hk).1.ne'⟩
    adjust K x (hd (Component.bitsBE K x)) = zabs (x : ZMod (modQ K)) := by
  have : NeZero (modQ K) := ⟨(modulus hk).1.ne'⟩
  rcases Nat.lt_or_eq_of_le hx with h | h
  · have hv : ((x : ZMod (modQ K))).val = x := ZMod.val_natCast_of_lt h
    have := magnitude hk (x : ZMod (modQ K))
    rwa [hv] at this
  · subst h
    have hs := hd_eq_true_iff (l := Component.bitsBE K (modQ K)) (n := K-1) (by simp; omega)
    rw [bitsVal_bitsBE_of_lt (modulus hk).2] at hs
    have hp : 2 ^ (K - 1) ≤ modQ K := by
      have : 2 ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
      unfold modQ; have := Nat.one_le_two_pow (n := K - 1); omega
    rw [hs.mpr hp, ZMod.natCast_self]
    simp [adjust, zabs]

theorem plus_raw (hk : 0 < K) (x y : ℕ) :
    ((value .plus K x y : ℕ) : ZMod (modQ K)) = (x : ZMod (modQ K)) + y := by
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY, adjust,
    Bool.false_eq_true, ite_false]
  rw [ZMod.natCast_mod, Nat.cast_add]

theorem minus_raw (hk : 0 < K) (x : ℕ) {y : ℕ} (hy : y ≤ modQ K) :
    ((value .minus K x y : ℕ) : ZMod (modQ K)) = (x : ZMod (modQ K)) - y := by
  have : NeZero (modQ K) := ⟨(modulus hk).1.ne'⟩
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY]
  rw [ZMod.natCast_mod, Nat.cast_add, cast_adjust_raw hy]
  simp [adjust, sub_eq_add_neg]

theorem times_raw (hk : 0 < K) {x y : ℕ} (hx : x ≤ modQ K) (hy : y ≤ modQ K)
    (hs : zabs (x : ZMod (modQ K)) ≤ 16) :
    ((value .times K x y : ℕ) : ZMod (modQ K)) = (x : ZMod (modQ K)) * y := by
  have : NeZero (modQ K) := ⟨(modulus hk).1.ne'⟩
  have hm := magnitude_raw hk hx
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY]
  rw [min_eq_right (hm.le.trans hs), ZMod.natCast_mod, Nat.cast_mul, cast_adjust_raw hx,
    cast_adjust_raw hy]
  split <;> simp

end Raw
end AdvancedCryptography.ExpLUT.Arch.Short

namespace AdvancedCryptography.ExpLUT.Arch.ShortDot

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib
open AdvancedCryptography.ExpLUT.Arch Dim

/-- The raw word at element `p` of buffer `b`. -/
def wv (s : Store) (b : String) (p : ℕ) : ℕ := ((s.lookup b).getD #[]).toList.getD p 0

theorem rv_eq (N K : ℕ) (s : Store) (b : String) (r : ℕ) :
    rv N K s b r = Negacyclic.ofCoeffs fun i => ((wv s b (r * N + i.val) : ℕ) : ZMod (modQ K)) := by
  unfold rv relems relem wv
  congr 1
  funext i
  rw [getD_drop']

theorem rdRef_one (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) :
    (rdRef κ s env r 1).getD 0 0 = wv s r.buf (r.idx.eval κ env) := by
  unfold rdRef wv
  simp [List.getD_eq_getElem?_getD]

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

/-- The raw words read by a safe reference are below `2^K`. -/
theorem wv_lt {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) {r : Ref} {E : String → ℕ}
    {K : ℕ} {nm : String} (h : InOK impl κ env E (pt nm 1 "K", r)) (hK : E "K" = K) :
    wv s r.buf (r.idx.eval κ env) < 2 ^ K := by
  obtain ⟨B, hB, -, hw⟩ := (bufOK_iff _ _).mp h
  obtain ⟨a, ha, -, hall⟩ := hs r.buf B hB
  unfold wv
  rw [ha, Option.getD_some]
  have hw' : B.width.eval κ env ≤ K := by simpa [pt, Size.eval, hK] using hw
  rw [List.getD_eq_getElem?_getD]
  cases h' : a.toList[r.idx.eval κ env]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact lt_of_lt_of_le (hall v (List.mem_of_getElem? h'))
      (Nat.pow_le_pow_right (by norm_num) hw')

include hc in
/-- **One word operation.** The output word gets the value of the operation on the two words
that were read; every other word of every buffer stays. -/
theorem wordCall {op : Op} (o : Short.Op) (hop : op.component = Short.component o) {r0 r1 ro : Ref}
    {env : String → ℕ} {s : Store} {K : ℕ}
    (hsafe : Safe impl κ (.call op ["K"] [r0, r1] [ro]) env) (hs : Fits impl κ env s)
    (hK : env "K" = K) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ ro.buf → t.lookup c = s.lookup c) ∧
      wv s r0.buf (r0.idx.eval κ env) < 2 ^ K ∧ wv s r1.buf (r1.idx.eval κ env) < 2 ^ K ∧
      ∀ p, wv t ro.buf p = if p = ro.idx.eval κ env then
        Short.value o K (wv s r0.buf (r0.idx.eval κ env)) (wv s r1.buf (r1.idx.eval κ env))
        else wv s ro.buf p)
      (Node.run impl κ H (.call op ["K"] [r0, r1] [ro]) env s) := by
  have hsafe' := hsafe
  obtain ⟨-, -, hin, -, -, hout⟩ := hsafe'
  rw [hop] at hin hout
  have hE : (Short.component o).env ((["K"] : List Size).map (·.eval κ env)) "K" = K := by
    simp [Short.component, Component.env, Size.eval, hK]
  have b0 := wv_lt impl κ hs (hin (pt "x" 1 "K", r0) (by simp [Short.component])) hE
  have b1 := wv_lt impl κ hs (hin (pt "y" 1 "K", r1) (by simp [Short.component])) hE
  obtain ⟨B, hB, hb1, -⟩ := (bufOK_iff _ _).mp (hout (pt "z" 1 "K", ro) (by simp [Short.component]))
  obtain ⟨a, ha, hsz, -⟩ := hs ro.buf B hB
  have hb1' : ro.idx.eval κ env + 1 ≤ a.size := by
    rw [hsz]; simpa [Short.component, pt, Size.eval] using hb1
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs
    (Y := [Short.value o K (wv s r0.buf (r0.idx.eval κ env)) (wv s r1.buf (r1.idx.eval κ env))])
    fun cs => ?_)
  · rintro t ⟨ht, hk, hw⟩
    refine ⟨ht, hk, b0, b1, fun p => ?_⟩
    have hw' := hw a ha
    show ((t.lookup ro.buf).getD #[]).toList.getD p 0 = if p = ro.idx.eval κ env then _ else
      ((s.lookup ro.buf).getD #[]).toList.getD p 0
    rw [hw', ha, Option.getD_some, Option.getD_some, getD_wr _ _ _ (by simpa using hb1')]
    by_cases hp : p = ro.idx.eval κ env
    · subst hp; simp
    · rw [if_neg (by simp; omega), if_neg hp]
  · rw [hop]
    show (Short.component o).meaning [env "K"] [rdRef κ s env r0 1, rdRef κ s env r1 1] cs = _
    simp only [Short.component, par, port, hK, List.getD_cons_zero, List.getD_cons_succ]
    rw [rdRef_one, rdRef_one]


theorem wv_congr {s t : Store} {b : String} (h : t.lookup b = s.lookup b) (p : ℕ) :
    wv t b p = wv s b p := by
  unfold wv; rw [h]

end Run

/-! ### The short product -/

theorem eval_plusV (κ : ℕ) (env : String → ℕ) (r : Ref) (v : String) :
    (plusV r v).idx.eval κ env = r.idx.eval κ env + env v := by
  simp [plusV, Index.eval, List.map_append, List.sum_append, Size.eval, Nat.add_assoc]

section Run2
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims}

/-- The scratch words, in the ring. -/
abbrev az (D : Dims) (t : Store) (p : ℕ) : ZMod (modQ D.K) := (wv t "Ak" p : ZMod (modQ D.K))

theorem le_q_of_lt {K x : ℕ} (h : x < 2 ^ K) : x ≤ modQ K := by unfold modQ; omega

include hc in
theorem runClear {env : String → ℕ} {s : Store} (hsafe : Safe impl κ sdClear env)
    (hs : Fits impl κ env s) (hN : env "N" = D.N) (hK : env "K" = D.K) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ p < 2 * D.N, az D t (D.N + p) = 0) (Node.run impl κ H sdClear env s) := by
  obtain ⟨nb, body⟩ := hsafe
  have h2 : (Size.mul 2 "N").eval κ env = 2 * D.N := by simp [Size.eval, hN]
  let I := fun k t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
    ∀ p < k, az D t (D.N + p) = 0
  have key := good_loop impl κ H NF (i := "zi") (n := .mul 2 "N") (env := env) (s := s)
    (b := .call ⟨WordSub, WordSub.tm⟩ ["K"] [akR "N" [("zi", 1)], akR "N" [("zi", 1)]]
      [akR "N" [("zi", 1)]]) I ?_ ⟨hs, fun _ _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  · rw [h2] at key; exact key
  intro k hk t ⟨ht, kt, zt⟩
  have hK' : bindVar env "zi" k "K" = D.K := by simp [bindVar, hK]
  have hidx : Index.eval κ (bindVar env "zi" k) ⟨"N", [("zi", 1)]⟩ = D.N + k := by
    simp [Index.eval, Size.eval, bindVar, hN]
  refine good_mono NF ?_ (wordCall impl κ H NF hc .minus rfl (body k hk)
    ((fits_bindVar impl κ k nb t).mpr ht) hK')
  rintro u ⟨hu, ku, b0, -, wu⟩
  refine ⟨(fits_bindVar impl κ k nb u).mp hu, fun c hc => (ku c hc).trans (kt c hc), fun p hp => ?_⟩
  simp only [akR] at b0 wu ku
  simp only [hidx] at b0 wu
  show ((wv u "Ak" (D.N + p) : ℕ) : ZMod (modQ D.K)) = 0
  rw [wu]
  by_cases hpk : p = k
  · subst hpk
    rw [if_pos rfl, Short.minus_raw D.K_pos _ (le_q_of_lt b0), sub_self]
  · rw [if_neg (by omega)]; exact zt p (by omega)

theorem coeff_wv (s : Store) (b : String) (o : ℕ) {i : ℕ} (hi : i < D.N) :
    ((wv s b (o * D.N + i) : ℕ) : ZMod (modQ D.K)) =
      EncRun.Schoolbook.coeff (D := D) (rv D.N D.K s b o) i := by
  rw [EncRun.Schoolbook.coeff, dif_pos hi, rv_eq, Negacyclic.coeffs_ofCoeffs]

include hc in
theorem runCell {x y : Ref} {env : String → ℕ} {s t : Store} {ox oy i j : ℕ}
    {u : ℕ → ZMod (modQ D.K)}
    (hsafe : Safe impl κ (sdCell x y) env) (ht : Fits impl κ env t)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hci : env "ci" = i) (hcj : env "cj" = j)
    (hi : i < D.N) (hj : j < D.N) (hxb : x.buf ≠ "Ak") (hyb : y.buf ≠ "Ak")
    (hx : x.idx.eval κ env = ox * D.N) (hy : y.idx.eval κ env = oy * D.N)
    (short : cnorm (rv D.N D.K s y.buf oy) ≤ 16)
    (kt : ∀ c, c ≠ "Ak" → t.lookup c = s.lookup c)
    (zt : ∀ p < 2 * D.N, az D t (D.N + p) = u p) :
    Good NF (fun t' => Fits impl κ env t' ∧ (∀ c, c ≠ "Ak" → t'.lookup c = s.lookup c) ∧
      ∀ p < 2 * D.N, az D t' (D.N + p) = u p + if i + j = p then
        EncRun.Schoolbook.coeff (D := D) (rv D.N D.K s y.buf oy) i *
          EncRun.Schoolbook.coeff (D := D) (rv D.N D.K s x.buf ox) j else 0)
      (Node.run impl κ H (sdCell x y) env t) := by
  obtain ⟨s1, s2, -⟩ := hsafe
  rw [sdCell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (wordCall impl κ H NF hc .times rfl s1 ht hK)
    fun t1 ⟨ht1, k1, b0, b1, w1⟩ => ?_
  refine good_mono NF ?_ (wordCall impl κ H NF hc .plus rfl s2 ht1 hK)
  rintro t2 ⟨ht2, k2, -, -, w2⟩
  have e3 : Index.eval κ env ⟨.mul 3 "N", []⟩ = 3 * D.N := by simp [Index.eval, Size.eval, hN]
  have eC : Index.eval κ env ⟨"N", [("ci", 1), ("cj", 1)]⟩ = D.N + (i + j) := by
    simp [Index.eval, Size.eval, hN, hci, hcj]
  simp only [eval_plusV] at b0 b1 w1
  simp only [akR, plusV] at b0 b1 w1 k1 w2 k2
  simp only [hx, hy, hci, hcj] at b0 b1 w1
  simp only [e3] at w1
  simp only [eC, e3] at w2
  have hyw : wv t y.buf (oy * D.N + i) = wv s y.buf (oy * D.N + i) := wv_congr (kt _ hyb) _
  have hxw : wv t x.buf (ox * D.N + j) = wv s x.buf (ox * D.N + j) := wv_congr (kt _ hxb) _
  rw [hyw] at b0 w1
  rw [hxw] at b1 w1
  have h3 : wv t1 "Ak" (3 * D.N) = Short.value .times D.K (wv s y.buf (oy * D.N + i))
      (wv s x.buf (ox * D.N + j)) := by rw [w1, if_pos rfl]
  have hold : ∀ p < 2 * D.N, wv t1 "Ak" (D.N + p) = wv t "Ak" (D.N + p) := fun p hp => by
    rw [w1, if_neg (by omega)]
  have cy := coeff_wv (D := D) s y.buf oy hi
  have cx := coeff_wv (D := D) s x.buf ox hj
  have hshort : zabs ((wv s y.buf (oy * D.N + i) : ℕ) : ZMod (modQ D.K)) ≤ 16 := by
    rw [cy, EncRun.Schoolbook.coeff, dif_pos hi]
    exact (zabs_coeffs_le_cnorm _ _).trans short
  refine ⟨ht2, fun c hc => (k2 c hc).trans ((k1 c hc).trans (kt c hc)), fun p hp => ?_⟩
  have zp := zt p hp
  simp only [az] at zp ⊢
  rw [w2]
  by_cases hpij : D.N + p = D.N + (i + j)
  · have hij : i + j = p := by omega
    rw [if_pos hpij, Short.plus_raw D.K_pos, h3, Short.times_raw D.K_pos (le_q_of_lt b0)
      (le_q_of_lt b1) hshort, ← hpij, hold p hp, zp, if_pos hij, cy, cx]
  · rw [if_neg hpij, hold p hp, zp, if_neg (by omega), add_zero]

include hc in
theorem runGrid {x y : Ref} {env : String → ℕ} {s : Store} {ox oy : ℕ}
    (hsafe : Safe impl κ (sdGrid x y) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hxb : x.buf ≠ "Ak") (hyb : y.buf ≠ "Ak")
    (hx : ∀ i j, x.idx.eval κ (bindVar (bindVar env "ci" i) "cj" j) = ox * D.N)
    (hy : ∀ i j, y.idx.eval κ (bindVar (bindVar env "ci" i) "cj" j) = oy * D.N)
    (short : cnorm (rv D.N D.K s y.buf oy) ≤ 16)
    (h0 : ∀ p < 2 * D.N, az D s (D.N + p) = 0) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ p < 2 * D.N, az D t (D.N + p) = EncRun.Schoolbook.rows (D := D)
        (rv D.N D.K s y.buf oy) (rv D.N D.K s x.buf ox) D.N p)
      (Node.run impl κ H (sdGrid x y) env s) := by
  obtain ⟨nbi, bodyi⟩ := hsafe
  have hNs : ("N" : Size).eval κ env = D.N := hN
  let a : Rg D := rv D.N D.K s y.buf oy
  let b : Rg D := rv D.N D.K s x.buf ox
  let I := fun i t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
    ∀ p < 2 * D.N, az D t (D.N + p) = EncRun.Schoolbook.rows a b i p
  have key := good_loop impl κ H NF (i := "ci") (n := "N") (env := env) (s := s)
    (b := .loop "cj" "N" (sdCell x y)) I ?_
    ⟨hs, fun _ _ => rfl, fun p hp => by rw [h0 p hp]; simp [EncRun.Schoolbook.rows]⟩
  · rw [hNs] at key; exact key
  intro i hi t ⟨ht, kt, zt⟩
  have hi' : i < D.N := by rw [hNs] at hi; exact hi
  obtain ⟨nbj, bodyj⟩ := bodyi i hi
  have hNi : ("N" : Size).eval κ (bindVar env "ci" i) = D.N := by simp [Size.eval, bindVar, hN]
  let J := fun j t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
    ∀ p < 2 * D.N, az D t (D.N + p) =
      EncRun.Schoolbook.rows a b i p + EncRun.Schoolbook.row a b i j p
  have key2 := good_loop impl κ H NF (i := "cj") (n := "N") (env := bindVar env "ci" i) (s := t)
    (b := sdCell x y) J ?_ ⟨ht, kt, fun p hp => by rw [zt p hp]; simp [EncRun.Schoolbook.row]⟩
  · rw [hNi] at key2
    refine good_mono NF ?_ key2
    rintro u ⟨hu, ku, zu⟩
    refine ⟨hu, ku, fun p hp => ?_⟩
    rw [zu p hp]
    simp [I, EncRun.Schoolbook.rows, Finset.sum_range_succ]
  intro j hj u ⟨hu, ku, zu⟩
  have hj' : j < D.N := by rw [hNi] at hj; exact hj
  have fitE : ∀ w, Fits impl κ (bindVar (bindVar env "ci" i) "cj" j) w ↔ Fits impl κ env w :=
    fun w => (fits_bindVar impl κ j nbj w).trans (fits_bindVar impl κ i nbi w)
  refine good_mono NF ?_ (runCell impl κ H NF hc (bodyj j hj) ((fitE u).mpr hu)
    (by simp [bindVar, hN]) (by simp [bindVar, hK]) (by simp [bindVar]) (by simp [bindVar])
    hi' hj' hxb hyb (hx i j) (hy i j) short ku zu)
  rintro w ⟨hw, kw, zw⟩
  refine ⟨(fitE w).mp hw, kw, fun p hp => ?_⟩
  rw [zw p hp]
  simp [J, a, b, EncRun.Schoolbook.row, Finset.sum_range_succ, add_assoc]

include hc in
theorem runFold {env : String → ℕ} {s : Store} (hsafe : Safe impl κ sdFold env)
    (hs : Fits impl κ env s) (hN : env "N" = D.N) (hK : env "K" = D.K) {R : ℕ → ZMod (modQ D.K)}
    (h0 : ∀ p < 2 * D.N, az D s (D.N + p) = R p) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ q < D.N, az D t q = R q - R (D.N + q)) (Node.run impl κ H sdFold env s) := by
  obtain ⟨nb, body⟩ := hsafe
  have hNs : ("N" : Size).eval κ env = D.N := hN
  let I := fun k t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
    (∀ p < 2 * D.N, az D t (D.N + p) = R p) ∧ ∀ q < k, az D t q = R q - R (D.N + q)
  have key := good_loop impl κ H NF (i := "zi") (n := "N") (env := env) (s := s)
    (b := .call ⟨WordSub, WordSub.tm⟩ ["K"] [akR "N" [("zi", 1)], akR (.mul 2 "N") [("zi", 1)]]
      [akR 0 [("zi", 1)]]) I ?_ ⟨hs, fun _ _ => rfl, h0, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · rw [hNs] at key
    exact good_mono NF (fun t ⟨a1, a2, _, a4⟩ => ⟨a1, a2, a4⟩) key
  intro k hk t ⟨ht, kt, rt, zt⟩
  have hk' : k < D.N := by rw [hNs] at hk; exact hk
  have hK' : bindVar env "zi" k "K" = D.K := by simp [bindVar, hK]
  have e1 : Index.eval κ (bindVar env "zi" k) ⟨"N", [("zi", 1)]⟩ = D.N + k := by
    simp [Index.eval, Size.eval, bindVar, hN]
  have e2 : Index.eval κ (bindVar env "zi" k) ⟨.mul 2 "N", [("zi", 1)]⟩ = D.N + (D.N + k) := by
    simp [Index.eval, Size.eval, bindVar, hN]; ring
  have e0 : Index.eval κ (bindVar env "zi" k) ⟨0, [("zi", 1)]⟩ = k := by
    simp [Index.eval, Size.eval, bindVar]
  refine good_mono NF ?_ (wordCall impl κ H NF hc .minus rfl (body k hk)
    ((fits_bindVar impl κ k nb t).mpr ht) hK')
  rintro u ⟨hu, ku, b0, b1, wu⟩
  simp only [akR] at b0 b1 wu ku
  simp only [e0, e1, e2] at b0 b1 wu
  refine ⟨(fits_bindVar impl κ k nb u).mp hu, fun c hc => (ku c hc).trans (kt c hc), fun p hp => ?_,
    fun q hq => ?_⟩
  · have rp := rt p hp
    simp only [az] at rp ⊢
    rw [wu, if_neg (by omega), rp]
  · simp only [az]
    rw [wu]
    by_cases hqk : q = k
    · subst hqk
      have r1 := rt q (by omega)
      have r2 := rt (D.N + q) (by omega)
      simp only [az] at r1 r2
      rw [if_pos rfl, Short.minus_raw D.K_pos _ (le_q_of_lt b1), r1, r2]
    · have zq := zt q (by omega)
      simp only [az] at zq
      rw [if_neg hqk, zq]

theorem fold_prod {t : Store} {a b : RR D.N D.K}
    (z3 : ∀ q < D.N, az D t q = EncRun.Schoolbook.rows (D := D) a b D.N q -
      EncRun.Schoolbook.rows (D := D) a b D.N (D.N + q)) :
    rv D.N D.K t "Ak" 0 = b * a := by
  rw [mul_comm]
  apply Negacyclic.ext
  funext k
  have hp := EncRun.Schoolbook.product (D := D) a b k
  have zk := z3 k k.isLt
  simp only [az] at zk
  rw [rv_eq, Negacyclic.coeffs_ofCoeffs, Nat.zero_mul, Nat.zero_add, zk, Nat.add_comm D.N]
  exact hp.symm

include hc in
/-- **The run of the short product**: `Ak[0, N)` holds `x · y`; only `Ak` changes. -/
theorem runShortProd {x y : Ref} {env : String → ℕ} {s : Store} {ox oy : ℕ}
    (hsafe : Safe impl κ (shortProd x y) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hxb : x.buf ≠ "Ak") (hyb : y.buf ≠ "Ak")
    (hx : ∀ i j, x.idx.eval κ (bindVar (bindVar env "ci" i) "cj" j) = ox * D.N)
    (hy : ∀ i j, y.idx.eval κ (bindVar (bindVar env "ci" i) "cj" j) = oy * D.N)
    (short : cnorm (rv D.N D.K s y.buf oy) ≤ 16) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      rv D.N D.K t "Ak" 0 = rv D.N D.K s x.buf ox * rv D.N D.K s y.buf oy)
      (Node.run impl κ H (shortProd x y) env s) := by
  obtain ⟨s1, s2, s3, -⟩ := hsafe
  rw [shortProd, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (runClear impl κ H NF hc s1 hs hN hK) fun t1 ⟨h1, k1, z1⟩ => ?_
  have short1 : cnorm (rv D.N D.K t1 y.buf oy) ≤ 16 := by rw [rv_congr (k1 _ hyb)]; exact short
  refine good_bind NF (runGrid impl κ H NF hc s2 h1 hN hK hxb hyb hx hy short1 z1)
    fun t2 ⟨h2, k2, z2⟩ => ?_
  refine good_mono NF ?_ (runFold impl κ H NF hc s3 h2 hN hK z2)
  rintro t3 ⟨h3, k3, z3⟩
  refine ⟨h3, fun c hc => (k3 c hc).trans ((k2 c hc).trans (k1 c hc)), ?_⟩
  rw [← rv_congr (k1 _ hxb) ox, ← rv_congr (k1 _ hyb) oy]
  exact fold_prod z3

end Run2

/-! ### Dot rows and tensor rows with short products -/

section Run3
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims}

/-- Four nested loop counters. -/
abbrev env4 (env : String → ℕ) (r c i j : ℕ) : String → ℕ :=
  bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" i) "cj" j

include hc in
/-- **One dot row with short products**, with the contract of `Tensor.runDotRow`. -/
theorem runDotRowS {x y : Ref} {cols : Size} {z : String} {r n o oy : ℕ} {env : String → ℕ}
    {s : Store}
    (safe : Safe impl κ (dotRowS cols x y z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hr : env "row" = r) (hn : cols.eval κ env = n) (dest : z ≠ "Ak")
    (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ c i j, x.idx.eval κ (bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j) =
      (o + (r * n + c)) * D.N)
    (hy : ∀ c i j, y.idx.eval κ (bindVar (bindVar (bindVar env "col" c) "ci" i) "cj" j) =
      (oy + c) * D.N)
    (short : ∀ c < n, cnorm (rv D.N D.K s y.buf (oy + c)) ≤ 16)
    {P T : List ℕ} (hp : P.length = r * D.N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      t.lookup z = some (P ++ rcoefs D.N D.K
        (∑ c ∈ Finset.range n, rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s y.buf (oy + c))
        ++ T.drop D.N).toArray)
      (Node.run impl κ H (dotRowS cols x y z) env s) := by
  obtain ⟨init, ⟨nb, loopSafe⟩, -⟩ := safe
  rw [dotRowS, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (Tensor.clearCell impl κ H NF hc init hs hN hK) fun u ⟨hu, ku, wu⟩ => ?_
  let value := fun k => ∑ c ∈ Finset.range k,
    rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s y.buf (oy + c)
  let I := fun k t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
    t.lookup z = some (P ++ rcoefs D.N D.K (value k) ++ T.drop D.N).toArray
  have h0 : I 0 u := by
    refine ⟨hu, fun b hb => ku b (by simpa using (show b ≠ z from fun e => hb (by simp [e]))), ?_⟩
    have w := wu _ hz
    have hd : Index.eval κ env ⟨0, [("row", "N")]⟩ = r * D.N := by
      simp [Index.eval, Size.eval, hr, hN, Nat.mul_comm]
    simp only [hd, wr, length_rcoefs_sf] at w
    rw [List.take_left' hp, ← List.drop_drop, List.drop_left' hp] at w
    simpa [value] using w
  have finish : I n = I (cols.eval κ env) := congrArg I hn.symm
  change Good NF (I n) _
  rw [finish]
  refine good_loop impl κ H NF I ?_ h0
  rintro c hc' t ⟨ht, kt, wt⟩
  obtain ⟨sC, sG, sF, addSafe, -⟩ := loopSafe c hc'
  rw [Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  let e := bindVar env "col" c
  have en : e "N" = D.N := by simp [e, bindVar, hN]
  have ek : e "K" = D.K := by simp [e, bindVar, hK]
  have hd : Index.eval κ e ⟨0, [("row", "N")]⟩ = r * D.N := by
    simp [e, Index.eval, Size.eval, bindVar, hr, hN, Nat.mul_comm]
  have hcn : c < n := by rw [← hn]; exact hc'
  have ht' := (fits_bindVar impl κ c nb t).mpr ht
  have xb : x.buf ≠ "Ak" := fun h => left (by simp [h])
  have yb : y.buf ≠ "Ak" := fun h => right (by simp [h])
  have shortT : cnorm (rv D.N D.K t y.buf (oy + c)) ≤ 16 := by
    rw [rv_congr (kt _ right)]; exact short c hcn
  refine good_bind NF (runClear impl κ H NF hc sC ht' en ek) fun t1 ⟨h1, k1, z1⟩ => ?_
  refine good_bind NF (runGrid impl κ H NF hc sG h1 en ek xb yb (hx c) (hy c)
    (by rw [rv_congr (k1 _ yb)]; exact shortT) z1) fun t2 ⟨h2, k2, z2⟩ => ?_
  refine good_bind NF (runFold impl κ H NF hc sF h2 en ek z2) fun t3 ⟨h3, k3, z3⟩ => ?_
  have prod := fold_prod z3
  rw [rv_congr (k1 _ xb), rv_congr (k1 _ yb)] at prod
  have ku' : ∀ b, b ≠ "Ak" → t3.lookup b = t.lookup b :=
    fun b hb => (k3 b hb).trans ((k2 b hb).trans (k1 b hb))
  refine good_mono NF ?_ (Tensor.addCell impl κ H NF hc addSafe h3 en ek hd (by simp [Index.eval]))
  rintro v ⟨hv, kv, wv'⟩
  refine ⟨(fits_bindVar impl κ c nb v).mp hv, ?_, ?_⟩
  · intro b hb
    have h : b ≠ z ∧ b ≠ "Ak" := by simpa using hb
    exact (kv b h.1).trans ((ku' b h.2).trans (kt b hb))
  · have wz := (ku' z dest).trans wt
    have a : rv D.N D.K t3 z r = value c := by
      rw [rv_of_lookup wz, List.toList_toArray]
      exact Tensor.acc hp D.K_pos
    rw [rv_congr (kt _ left), rv_congr (kt _ right)] at prod
    have w := wv' _ wz
    change v.lookup z = some (wr _ (Index.eval κ e ⟨0, [("row", "N")]⟩)
      (rcoefs D.N D.K (rv D.N D.K t3 z r + rv D.N D.K t3 "Ak" 0))) at w
    rw [hd, a, prod, wr_mid _ _ _ _ _ hp.symm (by simp)] at w
    simpa only [value, Finset.sum_range_succ] using w

include hc in
theorem runDotsS {x y : Ref} {cols : Size} {z : String} {rows : Size} {mm n o oy : ℕ}
    {env : String → ℕ} {s : Store}
    (safe : Safe impl κ (.loop "row" rows (dotRowS cols x y z)) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : rows.eval κ env = mm) (hn : ∀ r, cols.eval κ (bindVar env "row" r) = n)
    (dest : z ≠ "Ak") (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ r c i j, x.idx.eval κ (env4 env r c i j) = (o + (r * n + c)) * D.N)
    (hy : ∀ r c i j, y.idx.eval κ (env4 env r c i j) = (oy + c) * D.N)
    (short : ∀ c < n, cnorm (rv D.N D.K s y.buf (oy + c)) ≤ 16) :
    Good NF (fun t => Fits impl κ env t ∧
        Tensor.Done D.N D.K s t z (Tensor.dotAt D.N D.K n o oy s x y) mm)
      (Node.run impl κ H (.loop "row" rows (dotRowS cols x y z)) env s) := by
  subst mm
  obtain ⟨nb, body⟩ := safe
  let f := Tensor.dotAt D.N D.K n o oy s x y
  refine good_loop impl κ H NF (fun k t => Fits impl κ env t ∧ Tensor.Done D.N D.K s t z f k) ?_ ?_
  · rintro r hr t ⟨ht, kt, _, wt⟩
    have ht' := (fits_bindVar impl κ r nb t).mpr ht
    obtain ⟨first, _⟩ := body r hr
    obtain ⟨B, hB, _⟩ := (bufOK_iff _ _).mp (first.2.2.1 _ (List.Mem.head _))
    obtain ⟨a', ha', _⟩ := ht' z B hB
    obtain ⟨a, ha⟩ : ∃ a, s.lookup z = some a := by
      cases h : s.lookup z with
      | none => rw [h, Option.map_none, ha'] at wt; contradiction
      | some a => exact ⟨a, rfl⟩
    rw [ha, Option.map_some] at wt
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf] at wt
    refine good_mono NF ?_ (runDotRowS impl κ H NF hc (body r hr) ht'
      (by simpa [bindVar] using hN) (by simpa [bindVar] using hK)
      (r := r) (n := n) (by simp [bindVar]) (hn r) dest left right (hx r) (hy r)
      (fun c hc' => by rw [rv_congr (kt _ right)]; exact short c hc')
      (by simp) wt)
    rintro v ⟨hv, kv, wv⟩
    refine ⟨(fits_bindVar impl κ r nb v).mp hv,
      fun b hb => (kv b hb).trans (kt b hb), fun _ => ⟨a, ha⟩, ?_⟩
    have val : Tensor.dotAt D.N D.K n o oy t x y r = f r := by
      simp only [f, Tensor.dotAt, rv_congr (kt _ left), rv_congr (kt _ right)]
    change v.lookup z = some (rlist D.N D.K r f ++ rcoefs D.N D.K (Tensor.dotAt D.N D.K n o oy t x y r) ++
      (a.toList.drop (r * D.N)).drop D.N).toArray at wv
    rw [wv, val, ha, Option.map_some]
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf,
      rlist_succ', List.length_append, length_rcoefs_sf, List.drop_drop]
  · refine ⟨hs, fun _ _ => rfl, by simp, ?_⟩
    cases h : s.lookup z <;> simp [wr]

include hc in
/-- **The tensor rows with short products**, with the contract of `Tensor.run`, for short `VA`. -/
theorem runS {x : Ref} {z : String} {rows : Size} {mm n o : ℕ} {env : String → ℕ} {s : Store}
    (safe : Safe impl κ (tensorRowsS rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c i j, x.idx.eval κ (env4 env r c i j) = (o + (r * n + c)) * D.N)
    (short : ∀ c < n, cnorm (rv D.N D.K s "VA" c) ≤ 16) :
    Good NF (fun t => Fits impl κ env t ∧
        Tensor.Done D.N D.K s t z (Tensor.product D.N D.K n o s x) mm)
      (Node.run impl κ H (tensorRowsS rows x z) env s) := by
  have eq : Tensor.dotAt D.N D.K n o 0 s x ⟨"VA", ⟨0, [("col", "N")]⟩⟩ =
      Tensor.product D.N D.K n o s x := by
    funext r
    simp only [Tensor.dotAt, Tensor.product, Nat.zero_add]
  simpa only [tensorRowsS, tensorRowS, eq] using
    runDotsS impl κ H NF hc (cols := "G4") (y := ⟨"VA", ⟨0, [("col", "N")]⟩⟩)
      (rows := rows) (oy := 0) safe hs hN hK hm
      (by intro r; simp [Size.eval, bindVar, hn]) sep.dest sep.left sep.right hx
      (by intro r c i j; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
      (by simpa only [Nat.zero_add] using short)

include hc in
/-- **`Tensor.writeResult` for the short tensor rows.** -/
theorem writeResultS {x : Ref} {z : String} {rows : Size} {mm n ox : ℕ} {env : String → ℕ}
    {s : Store}
    (safe : Safe impl κ (tensorRowsS rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c i j, x.idx.eval κ (env4 env r c i j) = (ox + (r * n + c)) * D.N)
    (short : ∀ c < n, cnorm (rv D.N D.K s "VA" c) ≤ 16)
    {a b : Ref} (ha : a.buf = x.buf) (hb : b.buf = "VA")
    (ia : a.idx.eval κ env = ox * D.N) (ib : b.idx.eval κ env = 0 * D.N)
    {g : ℕ → RR D.N D.K}
    (hy : ∀ cs, MatMulT.meaning (([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env))
      ((MatMulT.inputs.zip [a, b]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MatMulT.env (([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist D.N D.K mm g]) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      ∀ arr, s.lookup z = some arr → t.lookup z = some (wr arr 0 (rlist D.N D.K mm g)))
      (Node.run impl κ H (tensorRowsS rows x z) env s) := by
  refine good_mono NF ?_ (runS impl κ H NF hc safe hs hN hK hm hn sep hx short)
  rintro t ⟨ht, h⟩
  refine ⟨ht, h.1, fun arr e => ?_⟩
  have he := hy []
  rw [show ([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env) = [mm, n, 1, D.N, D.K] by
    simp [Size.eval, hm, hn, hN, hK], reads_MatMulT] at he
  change [rlist D.N D.K (mm * 1) fun r => ∑ c ∈ Finset.range n,
    relems D.N D.K (rdRef κ s env a (mm * n * D.N)) (r / 1 * n + c) *
    relems D.N D.K (rdRef κ s env b (1 * n * D.N)) (r % 1 * n + c)] = _ at he
  simp only [Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add,
    Nat.one_mul, List.cons.injEq, and_true] at he
  rw [h.2.2, e, Option.map_some, ← he]
  congr 2
  apply rlist_congr
  intro r hr
  unfold Tensor.product
  refine Finset.sum_congr rfl fun c hc' => ?_
  have hcol := Finset.mem_range.mp hc'
  have hrow := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at hrow
  rw [relems_rdRef ia (Nat.mul_le_mul_right D.N (by omega)),
    relems_rdRef ib (Nat.mul_le_mul_right D.N hcol), ha, hb, Nat.zero_add]

end Run3
end AdvancedCryptography.ExpLUT.Arch.ShortDot
