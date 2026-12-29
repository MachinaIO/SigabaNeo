import PE.ExpLUT.RunShortDotSafe
import SigabaNeo.Trusted.Circuit.Cost
import PE.ExpLUT.Impl.WideDigit
import PE.ExpLUT.Impl.WideMul
import PE.ExpLUT.WideDigits
import PE.ExpLUT.RunDecShort
import PE.ExpLUT.RunShortDot

/-!
# Dot products with unsigned radix digits

The input references point to rings of N words of K bits each. The digit
operand is the second reference, but is fed to the *first* port of WideMul.
The environment variable E is the digit width. All columns share the same
2N convolution buckets. The final fold writes canonical coefficients directly
to the destination, so the whole row uses only 2N + 1 words of Ak.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.WideDot

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open ShortRow (wordAt slotRef bucketRef)
open EncRun.Schoolbook (coeff rows)

noncomputable def cell (x y : Ref) : Node := .seq [
  .call ⟨WideMul, WideMul.tm⟩ ["K", "E"] [wordAt y "ci", wordAt x "cj"] [slotRef],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [bucketRef, slotRef] [bucketRef]]

noncomputable def grid (cols : Size) (x y : Ref) : Node :=
  .loop "col" cols (.loop "ci" "N" (.loop "cj" "N" (cell x y)))

noncomputable def dotRowW (cols : Size) (x y : Ref) (z : String) : Node :=
  .seq [ShortRow.clear, grid cols x y, ShortRow.fold z]

/-- Decryption uses the transposed inverse in VA, with G4 columns. -/
def digitsRef : Ref := ⟨"VA", ⟨0, [("col", "N")]⟩⟩

noncomputable def wideRows (m : Size) (x : Ref) (z : String) : Node :=
  .loop "row" m (dotRowW "G4" x digitsRef z)

/-- No condition on the second word, including the all-ones encoding of zero. -/
theorem times_raw {K h d : ℕ} (v : ℕ) (hd : d < 2 ^ h) :
    (WideMulTM.value K h d v : ZMod (modQ K)) = (d : ZMod (modQ K)) * v := by
  rw [WideMulTM.value, Nat.mod_eq_of_lt hd, ZMod.natCast_mod, Nat.cast_mul]

/-- A raw bound avoids treating a noncanonical zero as a small digit. -/
def Digits (D : Dims) (h : ℕ) (s : Store) (b : String) (o n : ℕ) : Prop :=
  ∀ c < n, ∀ i < D.N, wd s b ((o + c) * D.N + i) < 2 ^ h

variable {D : Dims} {h : ℕ}

theorem Digits.congr {s t : Store} {b : String} {o n : ℕ}
    (d : Digits D h s b o n) (eq : t.lookup b = s.lookup b) : Digits D h t b o n := by
  intro c hc i hi
  rw [wd_congr eq]
  exact d c hc i hi

/-- A word from a canonical window, including an empty window. -/
theorem window_lt (x : Rg D) (j : ℕ) (i : Fin D.N) :
    ((Wide.window h x j).coeffs i).val < 2 ^ h := by
  rw [Wide.window, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The inverse may write a slice, leaving other words of the buffer intact. -/
theorem digits_windows {s : Store} {b : String} {a : Array ℕ} {o n : ℕ}
    (f : ℕ → Rg D) (j : ℕ → ℕ)
    (space : o * D.N + n * D.N ≤ a.size)
    (written : s.lookup b = some (wr a (o * D.N)
      (rlist D.N D.K n fun c => Wide.window h (f c) (j c)))) :
    Digits D h s b o n := by
  intro c hc i hi
  have bound : c * D.N + i < n * D.N := by
    have := Nat.mul_le_mul_right D.N hc
    rw [Nat.succ_mul] at this
    omega
  rw [wd_of_lookup written, getD_wr _ _ _ (by simpa using space), Nat.add_mul,
    ite_eq_left (by rw [length_rlist_sf]; omega), Nat.add_assoc, Nat.add_sub_cancel_left,
    getD_rlist _ hc hi]
  simp only [rcoefs, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi,
    Option.getD_some]
  exact (Nat.mod_le _ _).trans_lt (window_lt (f c) (j c) ⟨i, hi⟩)

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
theorem mulCall {a b out : Ref} {e : String → ℕ} {s : Store}
    (safe : Safe impl κ (.call ⟨WideMul, WideMul.tm⟩ ["K", "E"] [a,b] [out]) e)
    (hs : Fits impl κ e s) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ c, c ≠ out.buf → t.lookup c = s.lookup c) ∧
      ∀ p, wd t out.buf p = if p = out.idx.eval κ e then
        WideMulTM.value (e "K") (e "E") (wd s a.buf (a.idx.eval κ e))
          (wd s b.buf (b.idx.eval κ e)) else wd s out.buf p)
      (Node.run impl κ H (.call ⟨WideMul, WideMul.tm⟩ ["K", "E"] [a,b] [out]) e s) := by
  have hout := safe.2.2.2.2.2
  obtain ⟨B, hB, hl, -⟩ := (bufOK_iff _ _).mp
    (hout (pt "z" 1 "K", out) (by simp [WideMul, WideMulTM.component]))
  obtain ⟨arr, ha, hsz, -⟩ := hs out.buf B hB
  have bound : out.idx.eval κ e < arr.size := by rw [hsz]; simpa [pt, Size.eval] using hl
  refine good_mono NF ?_ (call1_vals impl κ H NF hc safe hs
    (Y := [WideMulTM.value (e "K") (e "E") (wd s a.buf (a.idx.eval κ e))
      (wd s b.buf (b.idx.eval κ e))]) (fun cs => ?_))
  · rintro t ⟨ht, kt, wt⟩
    exact ⟨ht, kt, wd_wr_one ha bound (wt arr ha)⟩
  · change WideMul.meaning [e "K", e "E"] [rdRef κ s e a 1, rdRef κ s e b 1] cs = _
    simp only [WideMul, WideMulTM.component, par, port, List.getD_cons_zero, List.getD_cons_succ]
    rw [ShortDot.rdRef_one, ShortDot.rdRef_one]
    rfl

include hc in
/-- The temporary slot is disjoint from every convolution bucket. -/
theorem runCell {x y : Ref} {e : String → ℕ} {s : Store} {i j : ℕ}
    (safe : Safe impl κ (cell x y) e) (hs : Fits impl κ e s)
    (hK : e "K" = D.K) (hN : e "N" = D.N) (hh : e "E" = h)
    (ei : e "ci" = i) (ej : e "cj" = j)
    (digit : wd s y.buf (y.idx.eval κ e + i) < 2 ^ h) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ k < 2 * D.N, (wd t "Ak" k : ZMod D.q) = wd s "Ak" k +
        if i + j = k then (wd s y.buf (y.idx.eval κ e + i) : ZMod D.q) *
          wd s x.buf (x.idx.eval κ e + j) else 0)
      (Node.run impl κ H (cell x y) e s) := by
  obtain ⟨sm, sa, -⟩ := safe
  rw [cell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (mulCall impl κ H NF hc sm hs) fun u ⟨hu, ku, wu⟩ => ?_
  refine good_mono NF ?_ (ShortDot.wordCall impl κ H NF hc .plus rfl sa hu hK)
  rintro t ⟨ht, kt, -, -, wt⟩
  have slot : slotRef.idx.eval κ e = 2 * D.N := by simp [slotRef, Index.eval, Size.eval, hN]
  have idx : bucketRef.idx.eval κ e = i + j := by simp [bucketRef, Index.eval, Size.eval, ei, ej]
  have shift (a : Ref) (v : String) :
      (wordAt a v).idx.eval κ e = a.idx.eval κ e + e v := ShortDot.eval_plusV κ e a v
  simp only [ShortRow.slotRef_buf, ShortRow.wordAt_buf, slot, shift, ei, ej, hK, hh] at wu
  simp only [ShortRow.bucketRef_buf, ShortRow.slotRef_buf, idx, slot,
    show ShortDot.wv = wd from rfl] at wt
  refine ⟨ht, fun c hc' => (kt c hc').trans (ku c hc'), fun k hk => ?_⟩
  rw [wt, wu k, ite_eq_right (Nat.ne_of_lt hk)]
  by_cases he : i + j = k
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl, wu (i + j), wu (2 * D.N), ite_eq_right (by omega), ite_eq_left rfl,
      Short.plus_raw D.K_pos, times_raw _ digit]
  · rw [ite_eq_right (Ne.symm he), ite_eq_right he, add_zero]

/-- The ordinary convolution sum, before the single negacyclic fold. -/
def buckets (D : Dims) (s : Store) (x y : Ref) (o oy r n k : ℕ) : ZMod D.q :=
  ∑ c ∈ Finset.range n, rows (D := D) (rv D.N D.K s y.buf (oy + c))
    (rv D.N D.K s x.buf (o + (r * n + c))) D.N k

theorem reduce (s : Store) (x y : Ref) (o oy r n : ℕ) (i : Fin D.N) :
    buckets D s x y o oy r n i - buckets D s x y o oy r n (D.N + i) =
      (Tensor.dotAt D.N D.K n o oy s x y r).coeffs i := by
  rw [Tensor.dotAt, Negacyclic.coeffs_sum, Finset.sum_apply, buckets, buckets,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (rv D.N D.K s x.buf _) _, EncRun.Schoolbook.product (D := D), add_comm D.N]

abbrev inner (e : String → ℕ) (c i j : ℕ) :=
  bindVar (bindVar (bindVar e "col" c) "ci" i) "cj" j

include hc in
/-- The grid also works when the buckets already contain a partial sum. -/
theorem runGrid {x y : Ref} {cols : Size} {e : String → ℕ} {s : Store} {r n o oy : ℕ}
    (safe : Safe impl κ (grid cols x y) e) (hs : Fits impl κ e s)
    (hK : e "K" = D.K) (hN : e "N" = D.N) (hh : e "E" = h) (hn : cols.eval κ e = n)
    (left : x.buf ≠ "Ak") (right : y.buf ≠ "Ak")
    (hx : ∀ c i j, x.idx.eval κ (inner e c i j) = (o + (r * n + c)) * D.N)
    (hy : ∀ c i j, y.idx.eval κ (inner e c i j) = (oy + c) * D.N)
    (digits : Digits D h s y.buf oy n) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ c, c ≠ "Ak" → t.lookup c = s.lookup c) ∧
      ∀ k < 2 * D.N, (wd t "Ak" k : ZMod D.q) = wd s "Ak" k + buckets D s x y o oy r n k)
      (Node.run impl κ H (grid cols x y) e s) := by
  subst n
  obtain ⟨nbc, bodyc⟩ := safe
  let P := fun t => Fits impl κ e t ∧ ∀ c, c ≠ "Ak" → t.lookup c = s.lookup c
  let V := fun t k => (wd t "Ak" k : ZMod D.q)
  let X : ℕ → Rg D := fun c => rv D.N D.K s x.buf (o + (r * cols.eval κ e + c))
  let Y : ℕ → Rg D := fun c => rv D.N D.K s y.buf (oy + c)
  refine good_mono NF (fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V (fun c => rows (Y c) (X c) D.N)
      ?_ ⟨hs, fun _ _ => rfl⟩)
  intro c hc' t ⟨ht, kt⟩
  obtain ⟨nbi, bodyi⟩ := bodyc c hc'
  have Ni : Size.eval κ (bindVar e "col" c) "N" = D.N := by simp [Size.eval, bindVar, hN]
  refine good_mono NF (fun t ht => ⟨ht.1, fun k hk => by
    have v := ht.2 k hk; rw [Ni] at v; exact v⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V
      (fun i => EncRun.Schoolbook.row (Y c) (X c) i D.N) ?_ ⟨ht, kt⟩)
  intro i hi u ⟨hu, ku⟩
  obtain ⟨nbj, bodyj⟩ := bodyi i hi
  rw [Ni] at hi
  have Nj : Size.eval κ (bindVar (bindVar e "col" c) "ci" i) "N" = D.N := by
    simp [Size.eval, bindVar, hN]
  refine good_mono NF (fun t ht => ⟨ht.1, fun k hk => by
    have v := ht.2 k hk; rw [Nj] at v; exact v⟩)
    (acc_loop impl κ H NF (L := 2 * D.N) P V
      (fun j k => if i + j = k then coeff (Y c) i * coeff (X c) j else 0) ?_ ⟨hu, ku⟩)
  intro j hj v ⟨hv, kv⟩
  have sf := bodyj j hj
  rw [Nj] at hj
  have fit (w : Store) : Fits impl κ (inner e c i j) w ↔ Fits impl κ e w :=
    (fits_bindVar impl κ j nbj w).trans
      ((fits_bindVar impl κ i nbi w).trans (fits_bindVar impl κ c nbc w))
  refine good_mono NF ?_ (runCell impl κ H NF hc (D := D) (h := h) sf ((fit v).mpr hv)
    (by simp [bindVar, hK]) (by simp [bindVar, hN]) (by simp [bindVar, hh])
    (i := i) (j := j) (by simp [bindVar]) (by simp [bindVar])
    (by rw [hy c i j, wd_congr (kv _ right)]; exact digits c hc' i hi))
  rintro w ⟨hw, kw, vw⟩
  refine ⟨⟨(fit w).mp hw, fun b hb => (kw b hb).trans (kv b hb)⟩, fun k hk => ?_⟩
  simp only [V, X, Y]
  rw [vw k hk, hx c i j, hy c i j, wd_congr (kv _ left), wd_congr (kv _ right),
    coeff_rv _ _ _ hi, coeff_rv _ _ _ hj]

include hc in
/-- One complete row, with the same destination slice as ShortDot.runDotRowS. -/
theorem runDotRowW {x y : Ref} {cols : Size} {z : String} {r n o oy : ℕ} {e : String → ℕ}
    {s : Store}
    (safe : Safe impl κ (dotRowW cols x y z) e) (hs : Fits impl κ e s)
    (hN : e "N" = D.N) (hK : e "K" = D.K) (hh : e "E" = h)
    (hr : e "row" = r) (hn : cols.eval κ e = n) (dest : z ≠ "Ak")
    (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ c i j, x.idx.eval κ (inner e c i j) = (o + (r * n + c)) * D.N)
    (hy : ∀ c i j, y.idx.eval κ (inner e c i j) = (oy + c) * D.N)
    (digits : Digits D h s y.buf oy n)
    {P T : List ℕ} (hp : P.length = r * D.N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ e t ∧ Tensor.Keep s t z ∧
      t.lookup z = some (P ++ rcoefs D.N D.K (Tensor.dotAt D.N D.K n o oy s x y r)
        ++ T.drop D.N).toArray)
      (Node.run impl κ H (dotRowW cols x y z) e s) := by
  obtain ⟨sc, sg, sf, -⟩ := safe
  have xl : x.buf ≠ "Ak" := fun eq => left (by simp [eq])
  have yr : y.buf ≠ "Ak" := fun eq => right (by simp [eq])
  rw [dotRowW, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (clear_run impl κ H NF hc sc hs hN hK) fun u ⟨hu, ku, vu⟩ => ?_
  refine good_bind NF (runGrid impl κ H NF hc sg hu hK hN hh hn xl yr hx hy
    (digits.congr (ku _ yr))) fun v ⟨hv, kv, vv⟩ => ?_
  have hzv := (kv z dest).trans ((ku z dest).trans hz)
  refine good_mono NF ?_ (fold_run impl κ H NF hc sf hv hK hN hr dest hp hzv)
  rintro t ⟨ht, kt, wt, bound⟩
  refine ⟨ht, fun b hb => ?_, ?_⟩
  · have hb' : b ≠ z ∧ b ≠ "Ak" := by simpa using hb
    exact (kt b hb'.1).trans ((kv b hb'.2).trans (ku b hb'.2))
  have val (k : ℕ) (hk : k < 2 * D.N) :
      (wd v "Ak" k : ZMod D.q) = buckets D s x y o oy r n k := by
    rw [vv k hk, vu k hk, zero_add]
    simp only [buckets, rv_congr (ku _ xl), rv_congr (ku _ yr)]
  have fw : foldWords D v = rcoefs D.N D.K (Tensor.dotAt D.N D.K n o oy s x y r) := by
    refine List.ext_getElem (by simp [foldWords]) fun i h1 h2 => ?_
    have hi : i < D.N := by simpa [foldWords] using h1
    simp only [foldWords, List.getElem_map, List.getElem_range, rcoefs, List.getElem_ofFn]
    have hlt : ((Tensor.dotAt D.N D.K n o oy s x y r).coeffs ⟨i, hi⟩).val < 2 ^ D.K :=
      (ZMod.val_lt _).trans_le D.q_le
    rw [Nat.mod_eq_of_lt hlt, ← ShortWord.val_value D.K_pos,
      ShortWord.minus_cast D.K_pos _ (le_modQ (bound i hi))]
    change ZMod.val ((_ : ZMod D.q) - _) = _
    rw [val i (by omega), val (D.N + i) (by omega), reduce s x y o oy r n ⟨i, hi⟩]
  rw [wt, fw]
include hc in
theorem runDotsW {x y : Ref} {cols : Size} {z : String} {rows : Size} {mm n o oy : ℕ}
    {env : String → ℕ} {s : Store}
    (safe : Safe impl κ (.loop "row" rows (dotRowW cols x y z)) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hh : env "E" = h)
    (hm : rows.eval κ env = mm) (hn : ∀ r, cols.eval κ (bindVar env "row" r) = n)
    (dest : z ≠ "Ak") (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ r c i j, x.idx.eval κ (ShortDot.env4 env r c i j) = (o + (r * n + c)) * D.N)
    (hy : ∀ r c i j, y.idx.eval κ (ShortDot.env4 env r c i j) = (oy + c) * D.N)
    (digits : Digits D h s y.buf oy n) :
    Good NF (fun t => Fits impl κ env t ∧
        Tensor.Done D.N D.K s t z (Tensor.dotAt D.N D.K n o oy s x y) mm)
      (Node.run impl κ H (.loop "row" rows (dotRowW cols x y z)) env s) := by
  subst mm
  obtain ⟨nb, body⟩ := safe
  let f := Tensor.dotAt D.N D.K n o oy s x y
  refine good_loop impl κ H NF (fun k t => Fits impl κ env t ∧ Tensor.Done D.N D.K s t z f k) ?_ ?_
  · rintro r hr t ⟨ht, kt, _, wt⟩
    have ht' := (fits_bindVar impl κ r nb t).mpr ht
    obtain ⟨-, -, ⟨-, foldBody⟩, -⟩ := body r hr
    have hNe : Size.eval κ (bindVar env "row" r) "N" = D.N := by simp [Size.eval, bindVar, hN]
    obtain ⟨-, -, -, -, -, hout⟩ := foldBody 0 (by rw [hNe]; exact D.N_pos)
    obtain ⟨B, hB, -, -⟩ := (bufOK_iff _ _).mp
      (hout (pt "z" 1 "K", ShortRow.outRef z) (by simp [WordSub, Short.component]))
    obtain ⟨a', ha', _⟩ := ht' z B hB
    obtain ⟨a, ha⟩ : ∃ a, s.lookup z = some a := by
      cases h : s.lookup z with
      | none => rw [h, Option.map_none, ha'] at wt; contradiction
      | some a => exact ⟨a, rfl⟩
    rw [ha, Option.map_some] at wt
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf] at wt
    refine good_mono NF ?_ (runDotRowW impl κ H NF hc (body r hr) ht'
      (by simpa [bindVar] using hN) (by simpa [bindVar] using hK) (by simpa [bindVar] using hh)
      (r := r) (n := n) (by simp [bindVar]) (hn r) dest left right (hx r) (hy r)
      (digits.congr (kt _ right))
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
/-- The decryption tensor with unsigned digits and the contract of `Tensor.run`. -/
theorem wideRows_run {x : Ref} {z : String} {rows : Size} {mm n o : ℕ} {env : String → ℕ} {s : Store}
    (safe : Safe impl κ (wideRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hh : env "E" = h)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c i j, x.idx.eval κ (ShortDot.env4 env r c i j) = (o + (r * n + c)) * D.N)
    (digits : Digits D h s "VA" 0 n) :
    Good NF (fun t => Fits impl κ env t ∧
        Tensor.Done D.N D.K s t z (Tensor.product D.N D.K n o s x) mm)
      (Node.run impl κ H (wideRows rows x z) env s) := by
  have eq : Tensor.dotAt D.N D.K n o 0 s x ⟨"VA", ⟨0, [("col", "N")]⟩⟩ =
      Tensor.product D.N D.K n o s x := by
    funext r
    simp only [Tensor.dotAt, Tensor.product, Nat.zero_add]
  simpa only [wideRows, digitsRef, eq] using
    runDotsW impl κ H NF hc (cols := "G4") (y := ⟨"VA", ⟨0, [("col", "N")]⟩⟩)
      (rows := rows) (oy := 0) safe hs hN hK hh hm
      (by intro r; simp [Size.eval, bindVar, hn]) sep.dest sep.left sep.right hx
      (by intro r c i j; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
      digits

include hc in
/-- Same addressing and ring result as ringResultShort at the decryption sites. -/
theorem ringResultWide {env : String → ℕ} {s : Store} {x : Ref} {z : String} {rows : Size}
    {mm n ox : ℕ}
    (safe : Safe impl κ (wideRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hh : env "E" = h)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Tensor.Apart x z)
    (hx : ∀ r c ci cj, (ShortRow.wordAt x "cj").idx.eval κ
      (bindVar (bindVar (bindVar (bindVar env "row" r) "col" c) "ci" ci) "cj" cj) =
        (ox + (r * n + c)) * D.N + cj)
    (digits : Digits D h s "VA" 0 n) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      ∀ r < mm * 1, rv D.N D.K t z (0 + r) =
        ∑ c ∈ Finset.range n, rv D.N D.K s x.buf (ox + (r / 1 * n + c)) *
          rv D.N D.K s "VA" (0 + (r % 1 * n + c)))
      (Node.run impl κ H (wideRows rows x z) env s) := by
  have base : ∀ r c i j, x.idx.eval κ (ShortDot.env4 env r c i j) =
      (ox + (r * n + c)) * D.N := by
    intro r c i j
    have eq := hx r c i j
    change (ShortDot.plusV x "cj").idx.eval κ (ShortDot.env4 env r c i j) = _ at eq
    rw [ShortDot.eval_plusV] at eq
    simpa [ShortDot.env4, bindVar] using eq
  refine good_mono NF ?_ (wideRows_run impl κ H NF hc safe hs hN hK hh hm hn sep base digits)
  rintro t ⟨ht, h⟩
  refine ⟨ht, h.1, fun r hr => ?_⟩
  simp only [Nat.mul_one, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.zero_mul] at *
  exact h.read D.K_pos r hr

end Run

section Safety
variable {impl : Implementation} {κ : ℕ}

/-- OutShape quantifies over arbitrary lists, even outside admissible inputs.
For K positive the final reduction alone gives the required bound. -/
theorem shape {K : ℕ} (hk : 0 < K) (h : ℕ) : OutShape WideMul [K,h] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun xs _ y hy => by
      simp only [List.mem_singleton] at hy
      subst y
      change WideMulTM.value K h _ _ < 2 ^ K
      exact (Nat.mod_lt _ (Short.modulus hk).1).trans (Short.modulus hk).2)

/-- Replacing the scalar product leaves every port width and count unchanged. -/
theorem safe_mul {a b out : Ref} {e : String → ℕ} (hk : 0 < e "K")
    (sf : Safe impl κ (.call ⟨ShortMul, ShortMul.tm⟩ ["K"] [a,b] [out]) e) :
    Safe impl κ (.call ⟨WideMul, WideMul.tm⟩ ["K","E"] [a,b] [out]) e := by
  obtain ⟨-, -, hin, -, -, hout⟩ := sf
  refine ⟨rfl, rfl, ?_, fun _ => rfl, shape hk _, ?_⟩
  · intro q hq
    change q ∈ [(pt "x" 1 "K", a), (pt "y" 1 "K", b)] at hq
    have hi := hin q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hi
  · intro q hq
    change q ∈ [(pt "z" 1 "K", out)] at hq
    have ho := hout q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact ho

theorem safe_wideRows_of {m : Size} {x : Ref} {z : String} {e : String → ℕ}
    (hk : 0 < e "K") (sf : Safe impl κ (shortRows m x z) e) :
    Safe impl κ (wideRows m x z) e := by
  obtain ⟨nr, br⟩ := sf
  refine ⟨nr, fun r hr => ?_⟩
  obtain ⟨sc, ⟨nc, bc⟩, sf, -⟩ := br r hr
  refine ⟨sc, ⟨nc, fun c hc => ?_⟩, sf, trivial⟩
  obtain ⟨ni, bi⟩ := bc c hc
  refine ⟨ni, fun i hi => ?_⟩
  obtain ⟨nj, bj⟩ := bi i hi
  refine ⟨nj, fun j hj => ?_⟩
  obtain ⟨sm, sa, -⟩ := bj j hj
  exact ⟨safe_mul (by simpa [bindVar] using hk) sm, sa, trivial⟩

end Safety

/-! ### The two decryption tensor layouts -/

section TensorLayout
open Matrix

variable {τ : ℕ}

/-- Number of columns of the transposed inverse. -/
abbrev C (τ : ℕ) := 2 * τ
abbrev G (τ : ℕ) := C τ * C τ

def pairIdx (c u : Col τ) := colIdx c * C τ + colIdx u

private def pairs (τ : ℕ) : (Col τ × Col τ) ≃ Fin (G τ) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

private theorem pairs_val (p : Col τ × Col τ) :
    (pairs τ p : ℕ) = pairIdx p.1 p.2 := by
  change (p.2.2 : ℕ) + τ * p.2.1 + (2 * τ) * ((p.1.2 : ℕ) + τ * p.1.1) = _
  unfold pairIdx C colIdx
  ring

theorem sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ k ∈ Finset.range (G τ), f k = ∑ c : Col τ, ∑ u : Col τ, f (pairIdx c u) := by
  rw [← sum_eq_range_of_equiv (pairs τ) pairs_val
    (fun p => f (pairIdx p.1 p.2)) f (fun _ => rfl), Fintype.sum_prod_type]

/-- The word contract of a canonical wide inverse. The transposed storage
puts the matrix column first and the digit index last. -/
def InverseAt (D : Dims) (h : ℕ) (s : Store) (M : Matrix (Fin 2) (Col τ) (Rg D)) : Prop :=
  ∀ (c u : Col τ) (i : Fin D.N), wd s "VA" (pairIdx c u * D.N + i) =
    ((Wide.window h (M u.1 c) u.2).coeffs i).val

variable {s : Store} {M : Matrix (Fin 2) (Col τ) (Rg D)}

/-- The scalar extractor on canonical input gives the exact stored word. -/
theorem InverseAt.of_words (words : ∀ (c u : Col τ) (i : Fin D.N),
    wd s "VA" (pairIdx c u * D.N + i) =
      WideDigitTM.value D.K h u.2 ((M u.1 c).coeffs i).val) : InverseAt D h s M := by
  intro c u i
  rw [words, Wide.window, Negacyclic.coeffs_ofCoeffs]
  exact WideDigitTM.residue h u.2 ((M u.1 c).coeffs i)

/-- Alternative interface for a producer proving a ring equality and
canonical storage separately. The latter excludes the all-ones word. -/
theorem InverseAt.of_canonical (cover : D.K ≤ h * τ)
    (rings : ∀ c u : Col τ, rv D.N D.K s "VA" (pairIdx c u) =
      (Wide.instanceOf D cover).ginv M u c)
    (canon : ∀ (c u : Col τ) (i : Fin D.N), wd s "VA" (pairIdx c u * D.N + i) < D.q) :
    InverseAt D h s M := by
  intro c u i
  have eq : (Wide.instanceOf D cover).ginv M u c = Wide.window h (M u.1 c) u.2 :=
    ginv_apply (S := Wide.instanceOf D cover) M u c
  rw [← eq, ← rings, coeffs_rv _ _ _ i.isLt, ZMod.val_natCast_of_lt (canon c u i)]

theorem InverseAt.congr {t : Store} (inv : InverseAt D h s M)
    (eq : t.lookup "VA" = s.lookup "VA") : InverseAt D h t M := by
  intro c u i
  rw [wd_congr eq, inv]

theorem InverseAt.digits (inv : InverseAt D h s M) : Digits D h s "VA" 0 (G τ) := by
  intro k hk i hi
  obtain ⟨⟨c, u⟩, eq⟩ := (pairs τ).surjective ⟨k, hk⟩
  have hv : pairIdx c u = k := (pairs_val (c, u)).symm.trans (congrArg Fin.val eq)
  rw [Nat.zero_add, ← hv, inv c u ⟨i, hi⟩]
  exact window_lt _ _ _

theorem InverseAt.read (inv : InverseAt D h s M) (cover : D.K ≤ h * τ) (c u : Col τ) :
    rv D.N D.K s "VA" (pairIdx c u) = (Wide.instanceOf D cover).ginv M u c := by
  have eq : (Wide.instanceOf D cover).ginv M u c = Wide.window h (M u.1 c) u.2 :=
    ginv_apply (S := Wide.instanceOf D cover) M u c
  rw [eq]
  apply Negacyclic.ext
  funext i
  rw [coeffs_rv _ _ _ i.isLt, inv c u i, ZMod.natCast_zmod_val]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {e : String → ℕ} {x : Ref} {z : String} {ox : ℕ}

/-- Matrix row stride in the flattened tensor. -/
def Address (κ : ℕ) (e : String → ℕ) (x : Ref) (ox τ N : ℕ) : Prop :=
  ∀ r c i j, x.idx.eval κ (ShortDot.env4 e r c i j) = (ox + (r * G τ + c)) * N

/-- A tensor starting at word offset base. -/
def input (b : String) (base : Size) : Ref :=
  ⟨b, ⟨base, [("row", .mul "G4" "N"), ("col", "N")]⟩⟩

theorem input_address {b : String} {base : Size} {N : ℕ}
    (hn : e "G4" = G τ) (hN : e "N" = N) (offset : base.eval κ e = ox * N)
    (br : base.mentions "row" = false) (bc : base.mentions "col" = false)
    (bi : base.mentions "ci" = false) (bj : base.mentions "cj" = false) :
    Address κ e (input b base) ox τ N := by
  intro r c i j
  have unchanged : base.eval κ (ShortDot.env4 e r c i j) = ox * N := by
    refine (eval_congr _ _ _ e ?_).trans offset
    intro v hv
    simp [Size.mentions] at br bc bi bj
    have ne (w : String) (hw : w ∉ base.vars) : v ≠ w := fun eq => hw (eq ▸ hv)
    simp [ShortDot.env4, bindVar, ne _ br, ne _ bc, ne _ bi, ne _ bj]
  simp [input, Index.eval, Size.eval, unchanged]
  simp [ShortDot.env4, bindVar, hn, hN]
  ring

include hc in
theorem runInverseRows {mrows : Size} {mm : ℕ}
    (safe : Safe impl κ (wideRows mrows x z) e) (hs : Fits impl κ e s)
    (hN : e "N" = D.N) (hK : e "K" = D.K) (hh : e "E" = h)
    (hm : mrows.eval κ e = mm) (hn : e "G4" = G τ) (sep : Tensor.Apart x z)
    (hx : Address κ e x ox τ D.N) (cover : D.K ≤ h * τ) (inv : InverseAt D h s M) :
    Good NF (fun t => Fits impl κ e t ∧ Tensor.Keep s t z ∧
      ∀ r < mm, rv D.N D.K t z r = ∑ c : Col τ, ∑ u : Col τ,
        rv D.N D.K s x.buf (ox + (r * G τ + pairIdx c u)) *
          (Wide.instanceOf D cover).ginv M u c)
      (Node.run impl κ H (wideRows mrows x z) e s) := by
  refine good_mono NF ?_ (wideRows_run impl κ H NF hc safe hs hN hK hh hm hn sep hx inv.digits)
  rintro t ⟨ht, done⟩
  refine ⟨ht, done.1, fun r hr => ?_⟩
  rw [done.read D.K_pos r hr, Tensor.product, sum_pairs]
  simp only [inv.read cover]

include hc in
/-- All public-key output entries, in the order (a, j, c, u). -/
theorem runMulPK {Ad : Dig τ → Matrix (Fin 2) (Col τ) (Rg D)}
    (safe : Safe impl κ (wideRows "M4" x z) e) (hs : Fits impl κ e s)
    (hN : e "N" = D.N) (hK : e "K" = D.K) (hh : e "E" = h)
    (hm : e "M4" = 2 * C τ) (hn : e "G4" = G τ) (sep : Tensor.Apart x z)
    (hx : Address κ e x ox τ D.N) (cover : D.K ≤ h * τ) (inv : InverseAt D h s M)
    (ha : ∀ (a : Fin 2) (j c u : Col τ),
      rv D.N D.K s x.buf (ox + ((a.val * C τ + colIdx j) * G τ + pairIdx c u)) =
        Ad (c.1, j, c.2) a u) :
    Good NF (fun t => Fits impl κ e t ∧ Tensor.Keep s t z ∧
      ∀ (a : Fin 2) (j : Col τ), rv D.N D.K t z (a.val * C τ + colIdx j) =
        mulPK (Wide.instanceOf D cover) M Ad a j)
      (Node.run impl κ H (wideRows "M4" x z) e s) := by
  refine good_mono NF ?_ (runInverseRows impl κ H NF hc safe hs hN hK hh hm hn sep hx cover inv)
  rintro t ⟨ht, kt, val⟩
  refine ⟨ht, kt, fun a j => ?_⟩
  have hj : colIdx j < C τ := mul_add_lt_mul j.1.isLt j.2.isLt
  rw [val _ (mul_add_lt_mul a.isLt hj)]
  simp only [ha]
  rfl

include hc in
/-- The digit contribution to each ciphertext output, in the order (j, c, u). -/
theorem runMulCd {cd : Dig τ → Col τ → Rg D}
    (safe : Safe impl κ (wideRows "C2" x z) e) (hs : Fits impl κ e s)
    (hN : e "N" = D.N) (hK : e "K" = D.K) (hh : e "E" = h)
    (hm : e "C2" = C τ) (hn : e "G4" = G τ) (sep : Tensor.Apart x z)
    (hx : Address κ e x ox τ D.N) (cover : D.K ≤ h * τ) (inv : InverseAt D h s M)
    (ha : ∀ j c u : Col τ, rv D.N D.K s x.buf (ox + (colIdx j * G τ + pairIdx c u)) =
        cd (c.1, j, c.2) u) :
    Good NF (fun t => Fits impl κ e t ∧ Tensor.Keep s t z ∧
      ∀ j : Col τ, rv D.N D.K t z (colIdx j) =
        ∑ c : Col τ, (cd (c.1, j, c.2) ᵥ* (Wide.instanceOf D cover).ginv M) c)
      (Node.run impl κ H (wideRows "C2" x z) e s) := by
  refine good_mono NF ?_ (runInverseRows impl κ H NF hc safe hs hN hK hh hm hn sep hx cover inv)
  rintro t ⟨ht, kt, val⟩
  refine ⟨ht, kt, fun j => ?_⟩
  have hj : colIdx j < C τ := mul_add_lt_mul j.1.isLt j.2.isLt
  rw [val _ hj]
  simp only [ha, Matrix.vecMul, dotProduct]

end TensorLayout

/-! ### Buffer bounds sufficient for decryption -/

section Layout
variable {I : Implementation} {κ : ℕ} {e : String → ℕ} {K N : ℕ}

/-- At least len words, each of width K. -/
def Room (I : Implementation) (κ : ℕ) (e : String → ℕ) (K : ℕ) (b : String) (len : ℕ) : Prop :=
  BufOK (fun B => len ≤ B.length.eval κ e ∧ B.width.eval κ e = K) (I.buffer? b)

private theorem Room.bind {b v : String} {len : ℕ} (a : Room I κ e K b len)
    (nv : NoBufVar I v) (k : ℕ) : Room I κ (bindVar e v k) K b len := by
  obtain ⟨B, hB, h⟩ := (bufOK_iff _ _).mp a
  obtain ⟨hl, hw⟩ := ShortDot.eval_bind_buf (κ := κ) nv hB e k
  exact (bufOK_iff _ _).mpr ⟨B, hB, by rw [hl, hw]; exact h⟩

private theorem Room.word {b : String} {len : ℕ} (a : Room I κ e K b len)
    (r : Ref) (hb : r.buf = b) (hk : e "K" = K) (hi : r.idx.eval κ e < len) :
    BufOK (fun B => r.idx.eval κ e + 1 ≤ B.length.eval κ e ∧ B.width.eval κ e ≤ e "K")
      (I.buffer? r.buf) ∧
    BufOK (fun B => r.idx.eval κ e + 1 ≤ B.length.eval κ e ∧ e "K" ≤ B.width.eval κ e)
      (I.buffer? r.buf) := by
  obtain ⟨B, hB, hl, hw⟩ := (bufOK_iff _ _).mp a
  rw [hb, hB, hk, bufOK_some, bufOK_some, hw]
  exact ⟨⟨hi.trans_le hl, le_rfl⟩, ⟨hi.trans_le hl, le_rfl⟩⟩

/-- Sufficient capacities for every iteration, with no hypothesis about
a previous circuit. The address contract uses the same stride as runMulPK
and runMulCd. -/
theorem safe_layout {m : Size} {x : Ref} {z : String} {ox τ M : ℕ}
    (hr : NoBufVar I "row") (hc : NoBufVar I "col") (hi : NoBufVar I "ci")
    (hj : NoBufVar I "cj") (hz : NoBufVar I "zi")
    (hN : e "N" = N) (hK : e "K" = K) (hk : 0 < K)
    (hm : m.eval κ e = M) (hn : e "G4" = G τ) (hx : Address κ e x ox τ N)
    (scratch : Room I κ e K "Ak" (2 * N + 1))
    (xs : Room I κ e K x.buf ((ox + M * G τ) * N))
    (ys : Room I κ e K "VA" (G τ * N))
    (zs : Room I κ e K z (M * N)) :
    Safe I κ (wideRows m x z) e := by
  refine ⟨hr, fun r hrow => ?_⟩
  rw [hm] at hrow
  refine ⟨⟨hz, fun k hk' => ?_⟩, ⟨hc, fun c hcol => ⟨hi, fun i hci =>
    ⟨hj, fun j hcj => ?_⟩⟩⟩, ⟨hz, fun k hk' => ?_⟩, trivial⟩
  · have lt : k < 2 * N := by simpa [Size.eval, bindVar, hN] using hk'
    have w := ((scratch.bind hr r).bind hz k).word ShortRow.loRef rfl (by simp [bindVar, hK])
      (by simp [ShortRow.loRef, Index.eval, Size.eval, bindVar]; omega)
    exact ShortDot.safe_word .minus WordSub.tm w.1 w.1 w.2
  · have ltC : c < G τ := by simpa [Size.eval, bindVar, hn] using hcol
    have ltI : i < N := by simpa [Size.eval, bindVar, hN] using hci
    have ltJ : j < N := by simpa [Size.eval, bindVar, hN] using hcj
    have keep : ShortDot.env4 e r c i j "K" = K := by simp [ShortDot.env4, bindVar, hK]
    have a := (((scratch.bind hr r).bind hc c).bind hi i).bind hj j
    have slot := a.word slotRef rfl keep (by simp [slotRef, Index.eval, Size.eval, bindVar, hN])
    have bucket := a.word bucketRef rfl keep
      (by simp [bucketRef, Index.eval, Size.eval, bindVar]; omega)
    have va := ((((ys.bind hr r).bind hc c).bind hi i).bind hj j).word
      (wordAt digitsRef "ci") rfl keep
      (by simpa [wordAt, digitsRef, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm] using
        mul_add_lt_mul ltC ltI)
    have xb := ((((xs.bind hr r).bind hc c).bind hi i).bind hj j).word
      (wordAt x "cj") rfl keep (by
        change (ShortDot.plusV x "cj").idx.eval κ (ShortDot.env4 e r c i j) < _
        rw [ShortDot.eval_plusV, hx]
        exact mul_add_lt_mul (Nat.add_lt_add_left (mul_add_lt_mul hrow ltC) ox)
          (by simpa [ShortDot.env4, bindVar] using ltJ))
    exact ⟨safe_mul (hk.trans_eq keep.symm)
        (ShortDot.safe_word .times ShortMul.tm va.1 xb.1 slot.2),
      ShortDot.safe_word .plus WordAdd.tm bucket.1 slot.1 bucket.2, trivial⟩
  · have lt : k < N := by simpa [Size.eval, bindVar, hN] using hk'
    have keep : bindVar (bindVar e "row" r) "zi" k "K" = K := by simp [bindVar, hK]
    have a := (scratch.bind hr r).bind hz k
    have lo := a.word ShortRow.loRef rfl keep
      (by simp [ShortRow.loRef, Index.eval, Size.eval, bindVar]; omega)
    have up := a.word ShortRow.hiRef rfl keep
      (by simp [ShortRow.hiRef, Index.eval, Size.eval, bindVar, hN]; omega)
    have out := ((zs.bind hr r).bind hz k).word (ShortRow.outRef z) rfl keep
      (by simpa [ShortRow.outRef, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm] using
        mul_add_lt_mul hrow lt)
    exact ShortDot.safe_word .minus WordSub.tm lo.1 up.1 out.2

end Layout

/-! ### Work charged by the circuit, including head moves -/

namespace Work

private theorem beqConst (a : Size) (n : ℕ) :
    (a == Size.const n) = true ↔ a = Size.const n := by
  cases a with
  | const k =>
    change (k == n) = true ↔ Size.const k = Size.const n
    simp
  | _ => simp; rfl

variable (κ : ℕ) (e : String → ℕ)

private theorem plus (a b : Size) :
    (a.plus b).eval κ e = a.eval κ e + b.eval κ e := by
  simp only [Size.plus, beqConst]
  split_ifs with ha hb <;> simp_all [Size.eval]

private theorem times (a b : Size) :
    (a.times b).eval κ e = a.eval κ e * b.eval κ e := by
  simp only [Size.times, Bool.or_eq_true, beqConst]
  split_ifs with hz ha hb
  · rcases hz with rfl | rfl <;> simp [Size.eval]
  · simp [ha, Size.eval]
  · simp [hb, Size.eval]
  · rfl

private theorem sum (l : List Size) :
    (Size.sum l).eval κ e = (l.map (Size.eval κ e)).sum := by
  have aux (a : Size) :
      (l.foldl Size.plus a).eval κ e = a.eval κ e + (l.map (Size.eval κ e)).sum := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih => simp [ih, plus, add_assoc]
  simpa [Size.sum, Size.eval] using aux (.const 0)

private theorem bind (a : Size) (v : String) (n : Size) :
    (a.subst1 v n).eval κ e = a.eval κ (bindVar e v (n.eval κ e)) := by
  unfold Size.subst1
  induction a with
  | var x => by_cases h : x = v <;> simp [Size.subst, Size.eval, bindVar, h]
  | _ => simp_all [Size.subst, Size.eval]

variable (I : Implementation)

private theorem const_resolve (n : ℕ) : I.resolve (.const n) = .const n := by
  unfold Implementation.resolve
  induction I.sizes.reverse with
  | nil => rfl
  | cons p l ih => exact ih

private theorem add_resolve (a b : Size) :
    I.resolve (.add a b) = .add (I.resolve a) (I.resolve b) := by
  unfold Implementation.resolve
  induction I.sizes.reverse generalizing a b with
  | nil => rfl
  | cons p l ih => exact ih (a.subst1 p.1 p.2) (b.subst1 p.1 p.2)

private theorem mul_resolve (a b : Size) :
    I.resolve (.mul a b) = .mul (I.resolve a) (I.resolve b) := by
  unfold Implementation.resolve
  induction I.sizes.reverse generalizing a b with
  | nil => rfl
  | cons p l ih => exact ih (a.subst1 p.1 p.2) (b.subst1 p.1 p.2)

private theorem mul_cost :
    I.callCost ⟨WideMul, WideMul.tm⟩ ["K","E"] =
      I.resolve (.mul (.add (.add "K" "E") 1) (.add "E" 1)) := rfl

private theorem short_cost (o : Short.Op) :
    I.callCost ⟨Short.component o, Short.impl o⟩ ["K"] = I.resolve "K" := rfl

private theorem mul_glue :
    I.callGlue ⟨WideMul, WideMul.tm⟩ ["K","E"] =
      Size.sum [I.resolve "K", I.resolve "K", I.resolve "K"] := rfl

private theorem short_glue (o : Short.Op) :
    I.callGlue ⟨Short.component o, Short.impl o⟩ ["K"] =
      Size.sum [I.resolve "K", I.resolve "K", I.resolve "K"] := rfl

/-- Work per row with n input rings. The terms in order are clear and fold,
the grid including its three counters, and the outer row counter and moves. -/
def rowWork (n N K h : ℕ) : ℕ :=
  3 * N * (1 + 10 * K) +
  n * (N * (N * ((K + h + 1) * (h + 1) + 13 * K + 1) + (1 + 6 * K)) + 1 + 4 * N * K) +
  (1 + 2 * (n * N + N) * K)

set_option maxHeartbeats 1000000 in
/-- Exact work for a tensor in the decryption layout, with any base offset
independent of the counters that move the input head. -/
theorem exact_work {m : Size} {b z : String} {base : Size} {M n N K h : ℕ}
    (hm : (I.resolve m).eval κ e = M)
    (hn : ∀ env, (I.resolve "G4").eval κ env = n)
    (hN : ∀ env, (I.resolve "N").eval κ env = N)
    (hK : ∀ env, (I.resolve "K").eval κ env = K)
    (hh : ∀ env, (I.resolve "E").eval κ env = h)
    (hb : I.widthOf b = I.resolve "K") (hz : I.widthOf z = I.resolve "K")
    (ha : I.widthOf "Ak" = I.resolve "K") (hd : I.widthOf "VA" = I.resolve "K")
    (br : base.mentions "row" = false) (bc : base.mentions "col" = false)
    (bi : base.mentions "ci" = false) (bj : base.mentions "cj" = false) :
    (Node.work I (wideRows m (input b base) z)).eval κ e = M * rowWork n N K h := by
  simp only [wideRows, dotRowW, grid, cell, ShortRow.clear, ShortRow.fold, Node.work,
    Node.workAll, leafCost, leafGlue, WordAdd, WordSub, WordAdd.tm, WordSub.tm,
    mul_cost, short_cost, mul_glue, short_glue, times, plus, bind, hm]
  simp only [roundGlue, Node.refs, Node.refsAll, ShortRow.loRef, ShortRow.hiRef,
    ShortRow.outRef, slotRef, bucketRef, digitsRef, wordAt, input, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, hb, hz, ha, hd]
  simp (config := {decide := true}) only [Index.linearIn, br, bc, bi, bj,
    List.all_cons, List.all_nil, Bool.not_false, Bool.true_and, ite_true,
    Index.coef, List.filterMap_cons, List.filterMap_nil, ite_false,
    show Size.sum [] = 0 from rfl, show ∀ a, Size.sum [a] = a from fun a => rfl]
  simp only [sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, times,
    add_resolve, mul_resolve, show I.resolve 0 = 0 from const_resolve I 0,
    show I.resolve 1 = 1 from const_resolve I 1, show I.resolve 2 = 2 from const_resolve I 2,
    Size.eval, hn, hN, hK, hh, rowWork]
  ring

/-- The grid dominates when both loop lengths are positive. -/
theorem rowWork_bounds {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (K h : ℕ) :
    let w := n * N ^ 2 * ((K + h + 1) * (h + 1))
    w ≤ rowWork n N K h ∧ rowWork n N K h ≤ 64 * w := by
  intro w
  have scale : K + 1 ≤ (K + h + 1) * (h + 1) :=
    (by omega : K + 1 ≤ K + h + 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have big : N ≤ n * N ^ 2 := by
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans (Nat.le_mul_of_pos_left _ hn)
  have a : N * (K + 1) ≤ w := Nat.mul_le_mul big scale
  have b : n * N * (K + 1) ≤ w := Nat.mul_le_mul
    (Nat.mul_le_mul_left n (Nat.le_self_pow (by decide : 2 ≠ 0) N)) scale
  have c : n * N ^ 2 * (K + 1) ≤ w := Nat.mul_le_mul_left _ scale
  have d : n ≤ n * N := Nat.le_mul_of_pos_right _ hN
  unfold rowWork
  dsimp only [w] at *
  constructor <;> nlinarith

end Work
end AdvancedCryptography.ExpLUT.Arch.WideDot
