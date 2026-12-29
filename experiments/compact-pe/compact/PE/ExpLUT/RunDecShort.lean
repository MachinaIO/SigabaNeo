import PE.ExpLUT.RunTensor
import PE.ExpLUT.RunEncSchoolbook
import PE.ExpLUT.RunDecRoundsNodes
import PE.ExpLUT.RunDecEvalBase

/-!
# Short products in `dec`

The four products `VecMat⟨1, 1, N, K⟩` of `dec` by the gadget digits `VA` (`G⁻¹`, binary
digits) are computed by `shortRows`: per coefficient pair one `ShortMul` (exact on a factor of
norm at most `16`) into `2N` word buckets, then the negacyclic fold. `shortRows_run` /
`ringResultShort` give the same conclusion as `Tensor.run` / `Tensor.ringResult` under the
shortness of the digits, and `ginv_short` / `eval_ginvAt_short` / `rounds_ginvAt_short` supply
it at the `dec` sites. `rounds_mulPKs` / `rounds_mulCds` are `rounds_mulPK` / `rounds_mulCd`
for `shortRows`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib

namespace ShortWord
open Turing SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith

set_option linter.unusedSectionVars false
variable {K : ℕ} [NeZero (modQ K)]

theorem cast_adjust_le {y : ℕ} (hy : y ≤ modQ K) (b : Bool) :
    ((Short.adjust K y b : ℕ) : ZMod (modQ K)) = if b then -(y : ZMod (modQ K)) else y := by
  cases b
  · simp [Short.adjust]
  · change ((modQ K - y : ℕ) : ZMod (modQ K)) = -(y : ZMod (modQ K))
    rw [Nat.cast_sub hy, ZMod.natCast_self, zero_sub]

theorem plus_cast (hK : 0 < K) (x y : ℕ) :
    ((Short.value .plus K x y : ℕ) : ZMod (modQ K)) = x + y := by
  simp only [Short.value, Nat.ne_of_gt hK, ite_false, Short.combine, Short.flipX, Short.flipY,
    Short.adjust, Bool.false_eq_true]
  rw [ZMod.natCast_mod, Nat.cast_add]

theorem minus_cast (hK : 0 < K) (x : ℕ) {y : ℕ} (hy : y ≤ modQ K) :
    ((Short.value .minus K x y : ℕ) : ZMod (modQ K)) = x - y := by
  simp only [Short.value, Nat.ne_of_gt hK, ite_false, Short.combine, Short.flipX, Short.flipY]
  rw [ZMod.natCast_mod, Nat.cast_add, cast_adjust_le hy]
  simp [Short.adjust, sub_eq_add_neg]

theorem hd_top (hK : 0 < K) : hd (Component.bitsBE K (modQ K)) = true := by
  have hq := Short.modulus hK
  have hs := hd_eq_true_iff (l := Component.bitsBE K (modQ K)) (n := K-1) (by simp; omega)
  rw [bitsVal_bitsBE_of_lt hq.2] at hs
  have hp : 2 ^ K = 2 ^ (K - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hK]
  have : 1 ≤ 2 ^ (K - 1) := Nat.one_le_two_pow
  exact hs.mpr (by unfold modQ; omega)

theorem times_cast (hK : 0 < K) {x y : ℕ} (hx : x ≤ modQ K) (hy : y ≤ modQ K)
    (hs : zabs (x : ZMod (modQ K)) ≤ 16) :
    ((Short.value .times K x y : ℕ) : ZMod (modQ K)) = x * y := by
  rcases Nat.lt_or_ge x (modQ K) with hxq | hxq
  · have hv : (x : ZMod (modQ K)).val = x := ZMod.val_cast_of_lt hxq
    have hmag := Short.magnitude hK (x : ZMod (modQ K))
    rw [hv] at hmag
    simp only [Short.value, Nat.ne_of_gt hK, ite_false, Short.combine, Short.flipX, Short.flipY]
    rw [hmag, min_eq_right hs, ← hmag, ZMod.natCast_mod, Nat.cast_mul, cast_adjust_le hx,
      cast_adjust_le hy]
    split <;> simp
  · have he : x = modQ K := le_antisymm hx hxq
    subst he
    simp only [Short.value, Nat.ne_of_gt hK, ite_false, Short.combine, Short.flipX, Short.flipY,
      hd_top hK, Short.adjust, ite_true, Nat.sub_self, min_eq_right (Nat.zero_le 16), zero_mul,
      Nat.zero_mod, Nat.cast_zero, ZMod.natCast_self]

theorem value_lt (hK : 0 < K) (op : Short.Op) (x y : ℕ) : Short.value op K x y < modQ K := by
  have hq := Short.modulus hK
  cases op <;> simp only [Short.value, Nat.ne_of_gt hK, ite_false, Short.combine] <;>
    exact Nat.mod_lt _ hq.1

theorem val_value (hK : 0 < K) (op : Short.Op) (x y : ℕ) :
    ((Short.value op K x y : ℕ) : ZMod (modQ K)).val = Short.value op K x y :=
  ZMod.val_cast_of_lt (value_lt hK op x y)

end ShortWord

/-- The word at element `i` of buffer `b`. -/
def wd (s : Store) (b : String) (i : ℕ) : ℕ := ((s.lookup b).getD #[]).toList.getD i 0

theorem wd_congr {s s' : Store} {b : String} (h : s'.lookup b = s.lookup b) (i : ℕ) :
    wd s' b i = wd s b i := by simp [wd, h]

theorem wd_of_lookup {s : Store} {b : String} {a : Array ℕ} (h : s.lookup b = some a) (i : ℕ) :
    wd s b i = a.toList.getD i 0 := by simp [wd, h]

theorem getD_take_one_drop (L : List ℕ) (i : ℕ) : ((L.drop i).take 1).getD 0 0 = L.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]

theorem getD_wr_one (a : Array ℕ) {i : ℕ} (w : ℕ) (h : i < a.size) (j : ℕ) :
    (wr a i [w]).toList.getD j 0 = if j = i then w else a.toList.getD j 0 := by
  rw [getD_wr _ _ _ (by simpa using h)]
  by_cases hj : j = i
  · subst hj; simp
  · rw [if_neg (by simp; omega), if_neg hj]

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A word Component** (`ShortMul`, `WordAdd`, `WordSub`): the single word it writes. -/
theorem short_call {op : Short.Op} {a b out : Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.call ⟨Short.component op, Short.impl op⟩ ["K"] [a, b] [out]) env)
    (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      ∀ arr, s.lookup out.buf = some arr → s'.lookup out.buf = some (wr arr (out.idx.eval κ env)
        [Short.value op (env "K") (wd s a.buf (a.idx.eval κ env)) (wd s b.buf (b.idx.eval κ env))]))
      (Node.run impl κ H (.call ⟨Short.component op, Short.impl op⟩ ["K"] [a, b] [out]) env s) := by
  refine call1_vals impl κ H NF hc hsafe hs (fun cs => ?_)
  change [[Short.value op _ _ _]] = _
  simp only [Short.component, pt, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    Size.eval, rdRef, SigabaNeo.Circuit.Ops.port, SigabaNeo.Circuit.Ops.par, List.getD_cons_zero,
    List.getD_cons_succ, getD_take_one_drop, wd]

/-- The words a word Component reads fit its width. -/
theorem short_inputs_lt {op : Short.Op} {a b out : Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.call ⟨Short.component op, Short.impl op⟩ ["K"] [a, b] [out]) env)
    (hs : Fits impl κ env s) :
    wd s a.buf (a.idx.eval κ env) < 2 ^ env "K" ∧ wd s b.buf (b.idx.eval κ env) < 2 ^ env "K" := by
  obtain ⟨-, -, hin, -⟩ := hsafe
  have one : ∀ (p : Port) (r : Ref), p.width = Size.var "K" →
      InOK impl κ env ((Short.component op).env [env "K"]) (p, r) →
      wd s r.buf (r.idx.eval κ env) < 2 ^ env "K" := by
    intro p r hp h
    obtain ⟨B, hB, -, hw⟩ := (bufOK_iff _ _).mp h
    obtain ⟨arr, ha, -, hlt⟩ := hs r.buf B hB
    rw [wd_of_lookup ha]
    have hw' : 2 ^ B.width.eval κ env ≤ 2 ^ env "K" := Nat.pow_le_pow_right (by norm_num)
      (by simpa [hp, Size.eval, Component.env, Short.component] using hw)
    rw [List.getD_eq_getElem?_getD]
    cases h : arr.toList[r.idx.eval κ env]? with
    | none => simp
    | some v => exact lt_of_lt_of_le (hlt v (List.mem_of_getElem? h)) hw'
  exact ⟨one _ a rfl (hin (pt "x" 1 "K", a) (by simp [Short.component])),
    one _ b rfl (hin (pt "y" 1 "K", b) (by simp [Short.component]))⟩

/-- The word a word Component writes is in bounds. -/
theorem short_out_lt {op : Short.Op} {a b out : Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.call ⟨Short.component op, Short.impl op⟩ ["K"] [a, b] [out]) env)
    (hs : Fits impl κ env s) :
    ∃ arr, s.lookup out.buf = some arr ∧ out.idx.eval κ env < arr.size := by
  obtain ⟨-, -, -, -, -, hout⟩ := hsafe
  obtain ⟨B, hB, h1, -⟩ := (bufOK_iff _ _).mp (hout (pt "z" 1 "K", out) (by simp [Short.component]))
  obtain ⟨arr, ha, hsz, -⟩ := hs out.buf B hB
  exact ⟨arr, ha, by rw [hsz]; simpa [pt, Size.eval] using h1⟩

end Run

/-! ### The short row: runs -/

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dim.Dims}

theorem wd_wr_one {s t : Store} {b : String} {arr : Array ℕ} (ha : s.lookup b = some arr)
    {i w : ℕ} (hi : i < arr.size) (ht : t.lookup b = some (wr arr i [w])) (j : ℕ) :
    wd t b j = if j = i then w else wd s b j := by
  rw [wd_of_lookup ht, getD_wr_one _ _ hi, wd_of_lookup ha]

theorem le_modQ {x K : ℕ} (h : x < 2 ^ K) : x ≤ modQ K := by unfold modQ; omega

/-- **Accumulating loop**: each iteration `k` adds `g k` to the view `V`. -/
theorem acc_loop {M : Type} [AddCommMonoid M] {i : String} {n : Size} {b : Node}
    {env : String → ℕ} {s : Store} {L : ℕ}
    (P : Store → Prop) (V : Store → ℕ → M) (g : ℕ → ℕ → M)
    (hstep : ∀ k < n.eval κ env, ∀ t, P t → Good NF (fun t' => P t' ∧ ∀ y < L, V t' y = V t y + g k y)
      (Node.run impl κ H b (bindVar env i k) t))
    (h0 : P s) :
    Good NF (fun t => P t ∧ ∀ y < L, V t y = V s y + ∑ k ∈ Finset.range (n.eval κ env), g k y)
      (Node.run impl κ H (.loop i n b) env s) := by
  refine good_loop impl κ H NF (fun c t => P t ∧ ∀ y < L, V t y = V s y + ∑ k ∈ Finset.range c, g k y)
    ?_ ⟨h0, fun y _ => by simp⟩
  rintro k hk t ⟨ht, hv⟩
  refine good_mono NF ?_ (hstep k hk t ht)
  rintro t' ⟨ht', hv'⟩
  refine ⟨ht', fun y hy => ?_⟩
  rw [hv' y hy, hv y hy, Finset.sum_range_succ, add_assoc]

include hc in
theorem clear_run {env : String → ℕ} {s : Store} (safe : Safe impl κ ShortRow.clear env)
    (hs : Fits impl κ env s) (hN : env "N" = D.N) (hK : env "K" = D.K) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ k < 2 * D.N, (wd t "Ak" k : ZMod D.q) = 0)
      (Node.run impl κ H ShortRow.clear env s) := by
  obtain ⟨nb, body⟩ := safe
  have he : (Size.mul 2 "N").eval κ env = 2 * D.N := by simp [Size.eval, hN]
  refine good_mono NF (fun t h => ⟨h.1, h.2.1, fun k hk => h.2.2 k (by rw [he]; exact hk)⟩)
    (good_loop impl κ H NF (fun c t => Fits impl κ env t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ k < c, (wd t "Ak" k : ZMod D.q) = 0) ?_ ⟨hs, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩)
  rintro k hk t ⟨ht, hkt, hv⟩
  have ht' := (fits_bindVar impl κ k nb t).mpr ht
  have sf := body k hk
  have hlo : ShortRow.loRef.idx.eval κ (bindVar env "zi" k) = k := by
    simp [ShortRow.loRef, Index.eval, Size.eval, bindVar]
  have hin := short_inputs_lt impl κ (op := .minus) sf ht'
  obtain ⟨arr, harr, hsz⟩ := short_out_lt impl κ (op := .minus) sf ht'
  simp only [ShortRow.loRef_buf] at hin harr
  refine good_mono NF ?_ (short_call impl κ H NF hc (op := .minus) sf ht')
  rintro t' ⟨hf, hk', hw⟩
  simp only [ShortRow.loRef_buf] at hk' hw
  refine ⟨(fits_bindVar impl κ k nb t').mp hf, fun c hc' => (hk' c hc').trans (hkt c hc'),
    fun j hj => ?_⟩
  simp only [hlo] at hin hsz hw
  have hw' := hw arr harr
  rw [wd_wr_one harr hsz hw' j]
  split_ifs with hjk
  · have hK' : bindVar env "zi" k "K" = D.K := by simp [bindVar, hK]
    rw [hK'] at hin ⊢
    change ((Short.value .minus D.K _ _ : ℕ) : ZMod (modQ D.K)) = 0
    rw [ShortWord.minus_cast D.K_pos _ (le_modQ hin.2), sub_self]
  · exact hv j (by omega)

include hc in
theorem cell_run {x : Ref} {e : String → ℕ} {t : Store} (safe : Safe impl κ (ShortRow.cell x) e)
    (ht : Fits impl κ e t) (hK : e "K" = D.K) (hN : e "N" = D.N) {ci cj : ℕ}
    (hci : e "ci" = ci) (hcj : e "cj" = cj) (hci' : ci < D.N) (hcj' : cj < D.N)
    (hshort : zabs ((wd t "VA" (ShortRow.digitRef.idx.eval κ e) : ℕ) : ZMod D.q) ≤ 16) :
    Good NF (fun t' => Fits impl κ e t' ∧ (∀ c, c ≠ "Ak" → t'.lookup c = t.lookup c) ∧
      ∀ k < 2 * D.N, (wd t' "Ak" k : ZMod D.q) = wd t "Ak" k +
        if ci + cj = k then (wd t "VA" (ShortRow.digitRef.idx.eval κ e) : ZMod D.q) *
          wd t x.buf ((ShortRow.wordAt x "cj").idx.eval κ e) else 0)
      (Node.run impl κ H (ShortRow.cell x) e t) := by
  obtain ⟨sf1, sf2, -⟩ := safe
  rw [ShortRow.cell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have hin1 := short_inputs_lt impl κ (op := .times) sf1 ht
  obtain ⟨arr, harr, hsz⟩ := short_out_lt impl κ (op := .times) sf1 ht
  simp only [ShortRow.wordAt_buf, ShortRow.digitRef_buf, ShortRow.slotRef_buf] at hin1 harr
  have hslot : ShortRow.slotRef.idx.eval κ e = 2 * D.N := by
    simp [ShortRow.slotRef, Index.eval, Size.eval, hN]
  have hbucket : ShortRow.bucketRef.idx.eval κ e = ci + cj := by
    simp [ShortRow.bucketRef, Index.eval, Size.eval, hci, hcj]
  refine good_bind NF (short_call impl κ H NF hc (op := .times) sf1 ht) fun t1 ⟨ht1, hk1, hw1⟩ => ?_
  simp only [ShortRow.wordAt_buf, ShortRow.digitRef_buf, ShortRow.slotRef_buf] at hk1 hw1
  have ha1 := hw1 arr harr
  rw [hslot] at ha1 hsz
  have hsz1 : (wr arr (2 * D.N) [Short.value .times (e "K") (wd t "VA" (ShortRow.digitRef.idx.eval κ e))
      (wd t x.buf ((ShortRow.wordAt x "cj").idx.eval κ e))]).size = arr.size :=
    size_wr _ _ _ (by simpa using hsz)
  have hw1' := wd_wr_one harr hsz ha1
  refine good_mono NF ?_ (short_call impl κ H NF hc (op := .plus) sf2 ht1)
  rintro t2 ⟨ht2, hk2, hw2⟩
  simp only [ShortRow.bucketRef_buf, ShortRow.slotRef_buf] at hk2 hw2
  refine ⟨ht2, fun c hc' => (hk2 c hc').trans (hk1 c hc'), fun k hk => ?_⟩
  have ha2 := hw2 _ ha1
  rw [hbucket, hslot] at ha2
  have hlt : ci + cj < arr.size := by omega
  rw [wd_wr_one ha1 (by rw [hsz1]; exact hlt) ha2 k, hw1' k]
  change _ = _ + if ci + cj = k then _ else _
  rw [if_neg (show k ≠ 2 * D.N by omega)]
  by_cases hkc : ci + cj = k
  · subst hkc
    rw [if_pos rfl, if_pos rfl]
    rw [hw1' (ci + cj), hw1' (2 * D.N), if_neg (by omega), if_pos rfl, hK]
    change ((Short.value .plus D.K _ _ : ℕ) : ZMod (modQ D.K)) = _
    rw [ShortWord.plus_cast D.K_pos]
    congr 1
    rw [hK] at hin1
    exact ShortWord.times_cast D.K_pos (le_modQ hin1.1) (le_modQ hin1.2) hshort
  · rw [if_neg (Ne.symm hkc), if_neg hkc, add_zero]

/-- The bucket `k` after the grid: the ordinary convolutions of the `n` products of row `r`. -/
def bucket (D : Dim.Dims) (s : Store) (xb : String) (o r n k : ℕ) : ZMod D.q :=
  ∑ c ∈ Finset.range n, ∑ ci ∈ Finset.range D.N, ∑ cj ∈ Finset.range D.N,
    if ci + cj = k then (wd s "VA" (c * D.N + ci) : ZMod D.q) *
      wd s xb ((o + (r * n + c)) * D.N + cj) else 0

include hc in
theorem grid_run {x : Ref} {e : String → ℕ} {s : Store} {r n o : ℕ}
    (safe : Safe impl κ (ShortRow.grid x) e) (hs : Fits impl κ e s)
    (hK : e "K" = D.K) (hN : e "N" = D.N) (hn : e "G4" = n) (left : x.buf ≠ "Ak")
    (hx : ∀ c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar e "col" c) "ci" ci) "cj" cj) = (o + (r * n + c)) * D.N + cj)
    (hshort : ∀ c < n, ∀ ci < D.N, zabs ((wd s "VA" (c * D.N + ci) : ℕ) : ZMod D.q) ≤ 16) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ k < 2 * D.N, (wd t "Ak" k : ZMod D.q) = wd s "Ak" k + bucket D s x.buf o r n k)
      (Node.run impl κ H (ShortRow.grid x) e s) := by
  obtain ⟨nbc, bodyc⟩ := safe
  let P : Store → Prop := fun t => Fits impl κ e t ∧ ∀ c, c ≠ "Ak" → t.lookup c = s.lookup c
  let V : Store → ℕ → ZMod D.q := fun t k => (wd t "Ak" k : ZMod D.q)
  let term : ℕ → ℕ → ℕ → ℕ → ZMod D.q := fun c ci cj k =>
    if ci + cj = k then (wd s "VA" (c * D.N + ci) : ZMod D.q) *
      wd s x.buf ((o + (r * n + c)) * D.N + cj) else 0
  have hG : Size.eval κ e "G4" = n := by simp [Size.eval, hn]
  refine good_mono NF (fun t h => ⟨h.1.1, h.1.2, fun k hk => by
    have := h.2 k hk; rw [hG] at this; exact this⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V (fun c k => ∑ ci ∈ Finset.range D.N,
      ∑ cj ∈ Finset.range D.N, term c ci cj k) ?_ ⟨hs, fun _ _ => rfl⟩)
  intro c hc' t ⟨ht, hkt⟩
  rw [hG] at hc'
  obtain ⟨nbci, bodyci⟩ := bodyc c (by rw [hG]; exact hc')
  have e1N : Size.eval κ (bindVar e "col" c) "N" = D.N := by simp [Size.eval, bindVar, hN]
  refine good_mono NF (fun t h => ⟨h.1, fun k hk => by
    have := h.2 k hk; rw [e1N] at this; exact this⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V (fun ci k => ∑ cj ∈ Finset.range D.N, term c ci cj k)
      ?_ ⟨ht, hkt⟩)
  intro ci hci t1 ⟨ht1, hkt1⟩
  rw [e1N] at hci
  obtain ⟨nbcj, bodycj⟩ := bodyci ci (by rw [e1N]; exact hci)
  have e2N : Size.eval κ (bindVar (bindVar e "col" c) "ci" ci) "N" = D.N := by
    simp [Size.eval, bindVar, hN]
  refine good_mono NF (fun t h => ⟨h.1, fun k hk => by
    have := h.2 k hk; rw [e2N] at this; exact this⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V (fun cj k => term c ci cj k) ?_ ⟨ht1, hkt1⟩)
  intro cj hcj t2 ⟨ht2, hkt2⟩
  rw [e2N] at hcj
  let e3 := bindVar (bindVar (bindVar e "col" c) "ci" ci) "cj" cj
  have hf3 : Fits impl κ e3 t2 := (fits_bindVar impl κ cj nbcj t2).mpr
    ((fits_bindVar impl κ ci nbci t2).mpr ((fits_bindVar impl κ c nbc t2).mpr ht2))
  have hdig : ShortRow.digitRef.idx.eval κ e3 = c * D.N + ci := by
    simp [e3, ShortRow.digitRef, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  have hVA : ∀ i, wd t2 "VA" i = wd s "VA" i := fun i => wd_congr (hkt2 "VA" (by decide)) i
  have hX : ∀ i, wd t2 x.buf i = wd s x.buf i := fun i => wd_congr (hkt2 x.buf left) i
  refine good_mono NF ?_ (cell_run impl κ H NF hc (bodycj cj (by rw [e2N]; exact hcj)) hf3
    (by simp [e3, bindVar, hK]) (by simp [e3, bindVar, hN]) (ci := ci) (cj := cj)
    (by simp [e3, bindVar]) (by simp [e3, bindVar]) hci hcj
    (by rw [hdig, hVA]; exact hshort c hc' ci hci))
  rintro t3 ⟨ht3, hkt3, hv3⟩
  refine ⟨⟨(fits_bindVar impl κ c nbc t3).mp ((fits_bindVar impl κ ci nbci t3).mp
    ((fits_bindVar impl κ cj nbcj t3).mp ht3)),
    fun b hb => (hkt3 b hb).trans (hkt2 b hb)⟩, fun k hk => ?_⟩
  show (wd t3 "Ak" k : ZMod D.q) = (wd t2 "Ak" k : ZMod D.q) + term c ci cj k
  rw [hv3 k hk, hdig, hx c ci cj, hVA, hX]

/-- The words of the reduction `lo − hi` of the buckets. -/
def foldWords (D : Dim.Dims) (s : Store) : List ℕ :=
  (List.range D.N).map fun i => Short.value .minus D.K (wd s "Ak" i) (wd s "Ak" (D.N + i))

include hc in
theorem fold_run {z : String} {e : String → ℕ} {s : Store} {r : ℕ}
    (safe : Safe impl κ (ShortRow.fold z) e) (hs : Fits impl κ e s)
    (hK : e "K" = D.K) (hN : e "N" = D.N) (hr : e "row" = r) (dest : z ≠ "Ak")
    {P T : List ℕ} (hp : P.length = r * D.N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ c, c ≠ z → t.lookup c = s.lookup c) ∧
      t.lookup z = some (P ++ foldWords D s ++ T.drop D.N).toArray ∧
      ∀ i < D.N, wd s "Ak" (D.N + i) < 2 ^ D.K)
      (Node.run impl κ H (ShortRow.fold z) e s) := by
  obtain ⟨nb, body⟩ := safe
  have hNe : Size.eval κ e "N" = D.N := by simp [Size.eval, hN]
  have hi : ∀ i < D.N, ShortRow.hiRef.idx.eval κ (bindVar e "zi" i) = D.N + i := by
    intro i _; simp [ShortRow.hiRef, Index.eval, Size.eval, bindVar, hN]
  have hlo : ∀ i, ShortRow.loRef.idx.eval κ (bindVar e "zi" i) = i := by
    intro i; simp [ShortRow.loRef, Index.eval, Size.eval, bindVar]
  have hout : ∀ i, (ShortRow.outRef z).idx.eval κ (bindVar e "zi" i) = r * D.N + i := by
    intro i; simp [ShortRow.outRef, Index.eval, Size.eval, bindVar, hN, hr, Nat.mul_comm]
  have hK' : ∀ i, bindVar e "zi" i "K" = D.K := by intro i; simp [bindVar, hK]
  have hbound : ∀ i < D.N, wd s "Ak" (D.N + i) < 2 ^ D.K := by
    intro i hi'
    have h := (short_inputs_lt impl κ (op := .minus) (body i (by rw [hNe]; exact hi'))
      ((fits_bindVar impl κ i nb s).mpr hs)).2
    simpa [hi i hi', hK'] using h
  let fw := foldWords D s
  have hfl : fw.length = D.N := by simp [fw, foldWords]
  refine good_mono NF (fun t h => ⟨h.1, h.2.1, by
    have h3 := h.2.2; rw [hNe, List.take_of_length_le (by omega)] at h3; exact h3, hbound⟩)
    (good_loop impl κ H NF (fun c t => Fits impl κ e t ∧ (∀ b, b ≠ z → t.lookup b = s.lookup b) ∧
      t.lookup z = some (P ++ fw.take c ++ T.drop c).toArray) ?_ ⟨hs, fun _ _ => rfl, by simpa using hz⟩)
  rintro c hc' t ⟨ht, hkt, hzt⟩
  rw [hNe] at hc'
  have sf := body c (by rw [hNe]; exact hc')
  have ht' := (fits_bindVar impl κ c nb t).mpr ht
  obtain ⟨arr, harr, hsz⟩ := short_out_lt impl κ (op := .minus) sf ht'
  simp only [ShortRow.outRef_buf, hout] at harr hsz
  rw [hzt] at harr
  cases harr
  have hTc : c < T.length := by
    simp only [List.size_toArray, List.length_append, List.length_take, List.length_drop, hfl] at hsz
    omega
  refine good_mono NF ?_ (short_call impl κ H NF hc (op := .minus) sf ht')
  rintro t' ⟨hf, hk', hw⟩
  simp only [ShortRow.outRef_buf, ShortRow.loRef_buf, ShortRow.hiRef_buf, hout, hlo, hi c hc',
    hK'] at hk' hw
  refine ⟨(fits_bindVar impl κ c nb t').mp hf, fun b hb => (hk' b hb).trans (hkt b hb), ?_⟩
  rw [hw _ hzt, wd_congr (hkt "Ak" (Ne.symm dest)), wd_congr (hkt "Ak" (Ne.symm dest)),
    List.drop_eq_getElem_cons hTc,
    show P ++ List.take c fw ++ T[c] :: List.drop (c + 1) T =
      (P ++ List.take c fw) ++ [T[c]] ++ List.drop (c + 1) T by simp,
    wr_mid _ _ _ _ _ (by simp [hp]; omega) (by simp), List.take_add_one]
  have hc2 : c < fw.length := by omega
  rw [List.getElem?_eq_getElem hc2]
  simp [fw, foldWords]

theorem coeffs_rv (s : Store) (b : String) (c : ℕ) {i : ℕ} (hi : i < D.N) :
    (rv D.N D.K s b c).coeffs ⟨i, hi⟩ = (wd s b (c * D.N + i) : ZMod D.q) := by
  simp [rv, relems, relem, Negacyclic.coeffs_ofCoeffs, getD_drop', wd]

theorem coeff_rv (s : Store) (b : String) (c : ℕ) {i : ℕ} (hi : i < D.N) :
    EncRun.Schoolbook.coeff (D := D) (rv D.N D.K s b c) i = (wd s b (c * D.N + i) : ZMod D.q) := by
  rw [EncRun.Schoolbook.coeff, dif_pos hi]
  exact coeffs_rv s b c hi

/-- **The negacyclic reduction of the buckets** is the row of products. -/
theorem bucket_sub (s : Store) (xb : String) (o r n : ℕ) {i : ℕ} (hi : i < D.N) :
    bucket D s xb o r n i - bucket D s xb o r n (D.N + i) =
      (∑ c ∈ Finset.range n, rv D.N D.K s xb (o + (r * n + c)) * rv D.N D.K s "VA" c :
        RR D.N D.K).coeffs ⟨i, hi⟩ := by
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, bucket, bucket, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (rv D.N D.K s xb _) _]
  have key : ∀ k, (∑ ci ∈ Finset.range D.N, ∑ cj ∈ Finset.range D.N,
      if ci + cj = k then (wd s "VA" (c * D.N + ci) : ZMod D.q) *
        wd s xb ((o + (r * n + c)) * D.N + cj) else 0) =
      EncRun.Schoolbook.rows (D := D) (rv D.N D.K s "VA" c) (rv D.N D.K s xb (o + (r * n + c))) D.N k := by
    intro k
    unfold EncRun.Schoolbook.rows EncRun.Schoolbook.row
    refine Finset.sum_congr rfl fun ci hci => Finset.sum_congr rfl fun cj hcj => ?_
    rw [coeff_rv _ _ _ (Finset.mem_range.mp hci), coeff_rv _ _ _ (Finset.mem_range.mp hcj)]
  rw [key, key, EncRun.Schoolbook.product (D := D), add_comm D.N i]

include hc in
/-- **One short row**: the ring `row` of `z` gets `Σ_c x_{row,c} VA_c`, exactly as `tensorRow`. -/
theorem row_run {x : Ref} {z : String} {e : String → ℕ} {s : Store} {r n o : ℕ}
    (safe : Safe impl κ (ShortRow.row x z) e) (hs : Fits impl κ e s)
    (hN : e "N" = D.N) (hK : e "K" = D.K) (hr : e "row" = r) (hn : e "G4" = n)
    (sep : Tensor.Apart x z)
    (hx : ∀ c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar e "col" c) "ci" ci) "cj" cj) = (o + (r * n + c)) * D.N + cj)
    (hshort : ∀ c < n, cnorm (rv D.N D.K s "VA" c) ≤ 16)
    {P T : List ℕ} (hp : P.length = r * D.N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ e t ∧ Tensor.Keep s t z ∧
      t.lookup z = some (P ++ rcoefs D.N D.K
        (∑ c ∈ Finset.range n, rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s "VA" c)
        ++ T.drop D.N).toArray)
      (Node.run impl κ H (ShortRow.row x z) e s) := by
  obtain ⟨sfc, sfg, sff, -⟩ := safe
  have left : x.buf ≠ "Ak" := fun h => sep.left (by simp [h])
  have xz : x.buf ≠ z := fun h => sep.left (by simp [h])
  rw [ShortRow.row, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (clear_run impl κ H NF hc sfc hs hN hK) fun t1 ⟨ht1, hk1, hv1⟩ => ?_
  have hVA1 : ∀ i, wd t1 "VA" i = wd s "VA" i := fun i => wd_congr (hk1 "VA" (by decide)) i
  have hX1 : ∀ i, wd t1 x.buf i = wd s x.buf i := fun i => wd_congr (hk1 x.buf left) i
  have hsh : ∀ c < n, ∀ ci < D.N, zabs ((wd t1 "VA" (c * D.N + ci) : ℕ) : ZMod D.q) ≤ 16 := by
    intro c hc' ci hci
    have h := (cnorm_le_iff _ _).mp (hshort c hc') ⟨ci, hci⟩
    rw [coeffs_rv] at h
    rw [hVA1]; exact h
  refine good_bind NF (grid_run impl κ H NF hc sfg ht1 hK hN hn left hx hsh)
    fun t2 ⟨ht2, hk2, hv2⟩ => ?_
  have hz2 : t2.lookup z = some (P ++ T).toArray :=
    (hk2 z sep.dest).trans ((hk1 z sep.dest).trans hz)
  refine good_mono NF ?_ (fold_run impl κ H NF hc sff ht2 hK hN hr sep.dest hp hz2)
  rintro t3 ⟨ht3, hk3, hz3, hb3⟩
  refine ⟨ht3, fun b hb => ?_, ?_⟩
  · have h : b ≠ z ∧ b ≠ "Ak" := by simpa using hb
    exact (hk3 b h.1).trans ((hk2 b h.2).trans (hk1 b h.2))
  have hword : ∀ i (hi : i < D.N), Short.value .minus D.K (wd t2 "Ak" i) (wd t2 "Ak" (D.N + i)) =
      ((∑ c ∈ Finset.range n, rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s "VA" c :
        RR D.N D.K).coeffs ⟨i, hi⟩).val % 2 ^ D.K := by
    intro i hi
    have hlt : ((∑ c ∈ Finset.range n, rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s "VA" c :
        RR D.N D.K).coeffs ⟨i, hi⟩).val < 2 ^ D.K := (ZMod.val_lt _).trans_le D.q_le
    rw [Nat.mod_eq_of_lt hlt, ← ShortWord.val_value D.K_pos]
    change ZMod.val (_ : ZMod D.q) = ZMod.val (_ : ZMod D.q)
    congr 1
    rw [ShortWord.minus_cast D.K_pos _ (le_modQ (hb3 i hi))]
    change (wd t2 "Ak" i : ZMod D.q) - (wd t2 "Ak" (D.N + i) : ZMod D.q) = _
    rw [hv2 i (by omega), hv2 (D.N + i) (by omega), hv1 i (by omega), hv1 (D.N + i) (by omega),
      zero_add, zero_add, ← bucket_sub s x.buf o r n hi]
    simp only [bucket, hVA1, hX1]
  have hfw : foldWords D t2 = rcoefs D.N D.K
      (∑ c ∈ Finset.range n, rv D.N D.K s x.buf (o + (r * n + c)) * rv D.N D.K s "VA" c) := by
    refine List.ext_getElem (by simp [foldWords]) fun i h1 h2 => ?_
    have hi : i < D.N := by simpa [foldWords] using h1
    simp only [foldWords, List.getElem_map, List.getElem_range, rcoefs, List.getElem_ofFn]
    exact hword i hi
  rw [hz3, hfw]

include hc in
/-- **All short rows**: the analogue of `Tensor.run` for `shortRows`. -/
theorem shortRows_run {env : String → ℕ} {s : Store} {x : Ref} {z : String} {rows : Size}
    {mm n o : ℕ}
    (safe : Safe impl κ (shortRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" ci) "cj" cj) =
        (o + (r * n + c)) * D.N + cj)
    (hshort : ∀ c < n, cnorm (rv D.N D.K s "VA" c) ≤ 16) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Done D.N D.K s t z (Tensor.product D.N D.K n o s x) mm)
      (Node.run impl κ H (shortRows rows x z) env s) := by
  subst mm
  obtain ⟨nb, body⟩ := safe
  let f := Tensor.product D.N D.K n o s x
  have left : x.buf ∉ [z, "Ak"] := sep.left
  refine good_loop impl κ H NF (fun k t => Fits impl κ env t ∧ Tensor.Done D.N D.K s t z f k) ?_ ?_
  · rintro r hr t ⟨ht, kt, _, wt⟩
    have ht' := (fits_bindVar impl κ r nb t).mpr ht
    have sf := body r hr
    obtain ⟨-, -, sff, -⟩ := sf
    obtain ⟨nbz, bodyz⟩ := sff
    have hNe : Size.eval κ (bindVar env "row" r) "N" = D.N := by simp [Size.eval, bindVar, hN]
    have sfz := bodyz 0 (by rw [hNe]; exact D.N_pos)
    obtain ⟨-, -, -, -, -, hout⟩ := sfz
    obtain ⟨B, hB, -, -⟩ := (bufOK_iff _ _).mp (hout (pt "z" 1 "K", ShortRow.outRef z) (by simp [WordSub, Short.component]))
    obtain ⟨a', ha', _⟩ := ht' z B hB
    obtain ⟨a, ha⟩ : ∃ a, s.lookup z = some a := by
      cases h : s.lookup z with
      | none =>
        rw [h, Option.map_none] at wt
        exact absurd (wt.symm.trans ha') (by simp)
      | some a => exact ⟨a, rfl⟩
    rw [ha, Option.map_some] at wt
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf] at wt
    have hsh : ∀ c < n, cnorm (rv D.N D.K t "VA" c) ≤ 16 := fun c hc' => by
      rw [rv_congr (kt "VA" sep.right)]; exact hshort c hc'
    refine good_mono NF ?_ (row_run impl κ H NF hc (body r hr) ht'
      (by simpa [bindVar] using hN) (by simpa [bindVar] using hK)
      (r := r) (n := n) (by simp [bindVar]) (by simpa [bindVar] using hn) sep (hx r) hsh
      (by simp) wt)
    rintro v ⟨hv, kv, wv⟩
    refine ⟨(fits_bindVar impl κ r nb v).mp hv,
      fun b hb => (kv b hb).trans (kt b hb), fun _ => ⟨a, ha⟩, ?_⟩
    have val : (∑ c ∈ Finset.range n, rv D.N D.K t x.buf (o + (r * n + c)) * rv D.N D.K t "VA" c) = f r := by
      simp only [f, Tensor.product, rv_congr (kt _ left),
        rv_congr (kt "VA" sep.right)]
    rw [wv, val, ha, Option.map_some]
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf,
      rlist_succ', List.length_append, length_rcoefs_sf, List.drop_drop]
  · refine ⟨hs, fun _ _ => rfl, by simp, ?_⟩
    cases h : s.lookup z <;> simp [wr]

include hc in
/-- **The ring view of `shortRows`**: the conclusion of `Tensor.ringResult`, for the short
digit factor. -/
theorem ringResultShort {env : String → ℕ} {s : Store} {x : Ref} {z : String} {rows : Size}
    {mm n ox : ℕ}
    (safe : Safe impl κ (shortRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" ci) "cj" cj) =
        (ox + (r * n + c)) * D.N + cj)
    (hshort : ∀ c < n, cnorm (rv D.N D.K s "VA" c) ≤ 16) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      ∀ r < mm * 1, rv D.N D.K t z (0 + r) =
        ∑ c ∈ Finset.range n, rv D.N D.K s x.buf (ox + (r / 1 * n + c)) *
          rv D.N D.K s "VA" (0 + (r % 1 * n + c)))
      (Node.run impl κ H (shortRows rows x z) env s) := by
  refine good_mono NF ?_ (shortRows_run impl κ H NF hc safe hs hN hK hm hn sep hx hshort)
  rintro t ⟨ht, h⟩
  refine ⟨ht, h.1, fun r hr => ?_⟩
  simp only [Nat.mul_one, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.zero_mul] at *
  exact h.read D.K_pos r hr

end Run

open Matrix Dim

section Run2
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dim.Dims}

/-! ### The digits are short -/

theorem col_of_lt {D : Dim.Dims} {k : ℕ} (hk : k < nC2 D) : ∃ c : Col D.K, colIdx c = k := by
  have hK := D.K_pos
  refine ⟨(⟨k / D.K, ?_⟩, ⟨k % D.K, Nat.mod_lt _ hK⟩), ?_⟩
  · have : k < 2 * D.K := hk
    exact Nat.div_lt_of_lt_mul (by linarith)
  · simp [colIdx, Nat.div_add_mod']

theorem short_of_cols {D : Dim.Dims} {s : Store} {b : String} {o : ℕ}
    (h : ∀ c ri : Col D.K, cnorm (rv D.N D.K s b (o + (colIdx c * nC2 D + colIdx ri))) ≤ 16) :
    ∀ c < nC2 D * nC2 D, cnorm (rv D.N D.K s b (o + c)) ≤ 16 := by
  intro c hc'
  have hpos : 0 < nC2 D := by have := D.K_pos; unfold nC2; omega
  obtain ⟨c1, h1⟩ := col_of_lt (D := D) (k := c / nC2 D) (Nat.div_lt_of_lt_mul hc')
  obtain ⟨c2, h2⟩ := col_of_lt (D := D) (k := c % nC2 D) (Nat.mod_lt _ hpos)
  have := h c1 c2
  rwa [h1, h2, Nat.div_add_mod'] at this

theorem ginv_short {D : Dim.Dims} (M : Matrix (Fin 2) (Col D.K) (Dim.Rg D)) (x c : Col D.K) :
    cnorm ((setting D).ginv M x c) ≤ 16 := by
  obtain ⟨r, i⟩ := x
  have h : (setting D).ginv M (r, i) c = binaryDigit (M r c) i := ginv_eq_binaryDigit D M r i c
  exact (le_of_eq (congrArg cnorm h)).trans ((cnorm_binaryDigit_le _ _).trans (by decide))

theorem rounds_ginvAt_short {D : Dim.Dims} {s : Store} {b : String}
    {M : Matrix (Fin 2) (Col D.K) (Dim.Rg D)} (hM : rounds_GinvAt D s b M) :
    ∀ c < nC2 D * nC2 D, cnorm (rv D.N D.K s b c) ≤ 16 := by
  intro c hc'
  simpa using short_of_cols (o := 0) (fun c ri => by rw [Nat.zero_add, hM]; exact ginv_short M ri c)
    c hc'

theorem eval_ginvAt_short {D : Dim.Dims} {s : Store} {b : String}
    {M : Matrix (Fin 2) (Col D.K) (Dim.Rg D)} (hM : eval_GinvAt s b 0 M) :
    ∀ c < nC2 D * nC2 D, cnorm (rv D.N D.K s b c) ≤ 16 := by
  intro c hc'
  simpa using short_of_cols (o := 0) (fun c ri => by rw [hM]; exact ginv_short M ri c) c hc'

/-! ### The Dec products by `G⁻¹(M)` with short rows -/

include hc in
/-- `rounds_mulPK` for `shortRows`. -/
theorem rounds_mulPKs {env : String → ℕ} {s : Store} {x : Ref} {z : String} {ox : ℕ}
    (hsafe : Safe impl κ (shortRows "M4" x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : env "M4" = nM4 D) (hn : env "G4" = nC2 D * nC2 D)
    (sep : Tensor.Apart x z)
    (hx : ∀ r c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" ci) "cj" cj) =
        (ox + (r * (nC2 D * nC2 D) + c)) * D.N + cj)
    {Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Dim.Rg D)} {M : Matrix (Fin 2) (Col D.K) (Dim.Rg D)}
    (hA : rounds_AdAt D s x.buf ox Ad) (hM : rounds_GinvAt D s "VA" M) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      MatAt D s' z 0 (mulPK (setting D) M Ad))
      (Node.run impl κ H (shortRows "M4" x z) env s) := by
  refine good_mono NF ?_ (ringResultShort impl κ H NF hc hsafe hs
    hN hK hm hn sep hx (rounds_ginvAt_short hM))
  rintro s' ⟨hf, hkeep, hval⟩
  refine ⟨hf, hkeep, fun a j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact rounds_entry_lt a j)]
  try dsimp only
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols2]
  simp only [mulPK, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x' _ => ?_
  try dsimp only
  rw [hM]
  congr 1
  refine (congrArg (rv D.N D.K s x.buf) ?_).trans (hA a j ri x')
  unfold adIdx
  ring

include hc in
/-- `rounds_mulCd` for `shortRows`. -/
theorem rounds_mulCds {env : String → ℕ} {s : Store} {x : Ref} {z : String} {ox : ℕ}
    (hsafe : Safe impl κ (shortRows "C2" x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hm : env "C2" = nC2 D) (hn : env "G4" = nC2 D * nC2 D)
    (sep : Tensor.Apart x z)
    (hx : ∀ r c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" ci) "cj" cj) =
        (ox + (r * (nC2 D * nC2 D) + c)) * D.N + cj)
    {cd : Dig D.K → Col D.K → Dim.Rg D} {M : Matrix (Fin 2) (Col D.K) (Dim.Rg D)}
    (hA : rounds_CdAt D s x.buf ox cd) (hM : rounds_GinvAt D s "VA" M) :
    Good NF (fun s' => Fits impl κ env s' ∧ Tensor.Keep s s' z ∧
      ColAt D s' z 0 (fun j => ∑ ri : Col D.K, (cd (ri.1, j, ri.2) ᵥ* (setting D).ginv M) ri))
      (Node.run impl κ H (shortRows "C2" x z) env s) := by
  refine good_mono NF ?_ (ringResultShort impl κ H NF hc hsafe hs
    hN hK hm hn sep hx (rounds_ginvAt_short hM))
  rintro s' ⟨hf, hkeep, hval⟩
  refine ⟨hf, hkeep, fun j => ?_⟩
  rw [hval _ (by rw [Nat.mul_one]; exact colIdx_lt j)]
  simp only [Nat.div_one, Nat.mod_one, zero_mul, zero_add]
  rw [rounds_sum_cols2]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [hM]
  congr 1
  refine (congrArg (rv D.N D.K s x.buf) ?_).trans (hA j ri x')
  unfold cdIdx
  ring

end Run2

end AdvancedCryptography.ExpLUT.Arch
