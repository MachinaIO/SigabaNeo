import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Blocks
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Clear

/-!
# The replaced oracle nodes: the random oracle's table

`run_lookup`: the node `Red.lookup` answers the query from the table held in the slots, or appends a
fresh value drawn from the coins.
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit

variable (C : Consts)

/-! ### Slots -/

theorem queryWord_fit {L : ℕ} {bs : List Bool} (h : bs.length ≤ L) :
    queryWord L (fit L (bitsToNats bs)) bs.length = bs := by
  have e : fit L (fit L (bitsToNats bs)) = fit L (bitsToNats bs) := fit_of_length (length_fit L _)
  simp only [queryWord, e]
  have h' : (bitsToNats bs).length ≤ L := by simpa using h
  have e2 : fit L (bitsToNats bs) = bitsToNats bs ++ List.replicate (L - bs.length) 0 := by
    rw [fit, List.take_append, List.take_of_length_le h']
    simp
  rw [e2]
  have : natsToBits (bitsToNats bs) = bs := natsToBits_bitsToNats bs
  simp only [natsToBits, List.map_append] at this ⊢
  rw [this, List.take_left' rfl]

theorem length_slotKey (t : List (List Bool × List Bool)) (i : ℕ) : (slotKey C t i).length = C.L := by
  unfold slotKey; split <;> simp

theorem length_slotVal (t : List (List Bool × List Bool)) (i : ℕ) : (slotVal C t i).length = C.V := by
  unfold slotVal; split <;> simp

theorem keys_read (t : List (List Bool × List Bool)) {k : ℕ} (hk : k < C.Q) :
    (((List.range C.Q).flatMap (slotKey C t)).drop (C.L * k)).take C.L = slotKey C t k :=
  block_read _ _ (length_slotKey C t) _ _ hk

theorem vals_read (t : List (List Bool × List Bool)) {k : ℕ} (hk : k < C.Q) :
    (((List.range C.Q).flatMap (slotVal C t)).drop (C.V * k)).take C.V = slotVal C t k :=
  block_read _ _ (length_slotVal C t) _ _ hk

theorem lens_read (g : ℕ → ℕ) {Q k : ℕ} (hk : k < Q) :
    (((List.range Q).map g).drop k).take 1 = [g k] := by
  have := block_read (fun i => [g i]) 1 (fun _ => rfl) Q k hk
  rw [map_eq_flatMap]
  simpa using this

theorem lookup_take_succ (t : List (List Bool × List Bool)) (q : List Bool) (k : ℕ) :
    List.lookup q (t.take (k + 1)) = (List.lookup q (t.take k)).or
      (match t[k]? with
       | some e => if q = e.1 then some e.2 else none
       | none => none) := by
  rw [List.take_add_one, List.lookup_append]
  congr 1
  cases t[k]? with
  | none => rfl
  | some e =>
    obtain ⟨x, v⟩ := e
    by_cases h : q = x
    · subst h; simp [List.lookup]
    · simp [List.lookup, h]

theorem slotLen_lt (t : List (List Bool × List Bool)) (hgood : ∀ e ∈ t, e.1.length ≤ C.L)
    (i : ℕ) : slotLen t i ≤ C.L := by
  unfold slotLen
  split
  · rename_i e he; exact hgood e (List.mem_of_getElem? he)
  · exact Nat.zero_le _

theorem bits_slotKey (t : List (List Bool × List Bool)) (i : ℕ) : ∀ x ∈ slotKey C t i, x ≤ 1 := by
  unfold slotKey; split
  · simp
  · intro x hx; rw [List.eq_of_mem_replicate hx]; omega

theorem bits_slotVal (t : List (List Bool × List Bool)) (i : ℕ) : ∀ x ∈ slotVal C t i, x ≤ 1 := by
  unfold slotVal; split
  · simp
  · intro x hx; rw [List.eq_of_mem_replicate hx]; omega

theorem bits_flatMap {f : ℕ → List ℕ} (hf : ∀ i, ∀ x ∈ f i, x ≤ 1) (Q : ℕ) :
    ∀ x ∈ (List.range Q).flatMap f, x ≤ 1 := by
  intro x hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨i, -, hi⟩ := hx
  exact hf i x hi

/-! ### The facts the lookup starts from -/

/-- The own contents before the lookup: the query, the table `t` in the slots, zero scratch. -/
structure LkPre (F : String → List ℕ) (t : List (List Bool × List Bool)) (q : List Bool) :
    Prop where
  hq : F "r.q" = fit C.L (bitsToNats q)
  hk : F "r.k" = [q.length]
  hcnt : F "r.cnt" = [t.length]
  hkeys : F "r.keys" = (List.range C.Q).flatMap (slotKey C t)
  hlens : F "r.lens" = (List.range C.Q).map (slotLen t)
  hvals : F "r.vals" = (List.range C.Q).flatMap (slotVal C t)
  hj : F "r.j" = [0]
  hlt : F "r.lt" = [0]
  heq : F "r.eq" = [0]
  ht : F "r.t" = [0]
  hhit : F "r.hit" = [0]
  hfd : F "r.fd" = [0]
  hwr : F "r.wr" = [0]
  ha : F "r.a" = List.replicate C.Lans 0
  hy : F "r.y" = List.replicate C.V 0

/-- The global facts of the lookup. -/
structure LkGlob (t : List (List Bool × List Bool)) (q : List Bool) : Prop where
  qL : q.length ≤ C.L
  tQ : t.length < C.Q
  good : ∀ e ∈ t, e.1.length ≤ C.L ∧ e.2.length = C.V
  wide : WideEnough C

/-- The answer found among the first `k` slots. -/
def ans1 (t : List (List Bool × List Bool)) (q : List Bool) (k : ℕ) : List ℕ :=
  match List.lookup q (t.take k) with
  | some y => bitsToNats y
  | none => List.replicate C.V 0

/-- The names the first scan writes. -/
def l1names : List String := ["r.j", "r.lt", "r.eq", "r.t", "r.hit", "r.a", "r.fd"]

/-- The invariant of the first scan after `k` slots. -/
def Inv1 (F : String → List ℕ) (t : List (List Bool × List Bool)) (q : List Bool) (k : ℕ)
    (G : String → List ℕ) : Prop :=
  (∀ n, n ∉ l1names → G n = F n) ∧
  (∃ z, G "r.j" = [z] ∧ z < 2 ^ C.W) ∧ (∃ z, G "r.lt" = [z] ∧ z ≤ 1) ∧
  (∃ z, G "r.eq" = [z] ∧ z ≤ 1) ∧ (∃ z, G "r.t" = [z] ∧ z ≤ 1) ∧
  (∃ z, G "r.hit" = [z] ∧ z ≤ 1) ∧
  G "r.fd" = [(List.lookup q (t.take k)).isSome.toNat] ∧
  G "r.a" = ans1 C t q k ++ List.replicate (C.Lans - C.V) 0

theorem wide_facts (hw : WideEnough C) :
    C.L < 2 ^ C.W ∧ C.Q < 2 ^ C.W ∧ C.Lans < 2 ^ C.W ∧ C.V ≤ C.Lans ∧ C.κ < 2 ^ C.W := by
  unfold WideEnough at hw
  refine ⟨by omega, by omega, by omega, by unfold Consts.Lans; omega, by omega⟩

/-- One slot of the first scan of `lookup`, on general contents. -/
theorem step1 (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (j : String) (k : ℕ) (z1 z2 z3 z4 z5 fd cnt kk : ℕ)
    (h1 : F "r.j" = [z1]) (h2 : F "r.lt" = [z2]) (h3 : F "r.eq" = [z3]) (h4 : F "r.t" = [z4]) (h5 : F "r.hit" = [z5])
    (hfd : F "r.fd" = [fd]) (hcnt : F "r.cnt" = [cnt]) (hk : F "r.k" = [kk])
    (hq : (F "r.q").length = C.L) (hqb : ∀ x ∈ F "r.q", x ≤ 1)
    (hkeys : (F "r.keys").length = C.Q * C.L) (hkb : ∀ x ∈ F "r.keys", x ≤ 1)
    (hlens : (F "r.lens").length = C.Q) (hlb : ∀ x ∈ F "r.lens", x < 2 ^ C.W)
    (hvals : (F "r.vals").length = C.Q * C.V) (hvb : ∀ x ∈ F "r.vals", x ≤ 1)
    (ha : (F "r.a").length = C.Lans) (hab : ∀ x ∈ F "r.a", x ≤ 1)
    (hz1 : z1 < 2 ^ C.W) (hz2 : z2 ≤ 1) (hz3 : z3 ≤ 1) (hz4 : z4 ≤ 1) (hz5 : z5 ≤ 1) (hfd' : fd ≤ 1)
    (hcnt2 : cnt < 2 ^ C.W)
    (hkk : kk < 2 ^ C.W) (hkQ : k < C.Q) (hQW : C.Q < 2 ^ C.W) (hVA : C.V ≤ C.Lans)
    (hkL : C.L * k + C.L ≤ C.Q * C.L) (hkV : C.V * k + C.V ≤ C.Q * C.V) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.seq [
      .call oConst [cs C.W, .var j] [] [fr "r.j"],
      .call oLt [cs C.W] [fr "r.j", fr "r.cnt"] [fr "r.lt"],
      .call oKeyEq [cs C.L, cs C.W] [fr "r.q", fr "r.k", frj "r.keys" j C.L, frj "r.lens" j 1]
        [fr "r.eq"],
      .call oAnd [] [fr "r.eq", fr "r.lt"] [fr "r.t"],
      .call oAndNot [] [fr "r.t", fr "r.fd"] [fr "r.hit"],
      .call oMux [cs C.V, cs 1] [fr "r.hit", frj "r.vals" j C.V, fr "r.a"] [fr "r.a"],
      .call oOr [] [fr "r.fd", fr "r.hit"] [fr "r.fd"]]) (bindVar env j k)
      (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧
    (∀ n, n ≠ "r.j" → n ≠ "r.lt" → n ≠ "r.eq" → n ≠ "r.t" → n ≠ "r.hit" → n ≠ "r.a" →
      n ≠ "r.fd" → G n = F n) ∧
    (∃ z, G "r.j" = [z] ∧ z < 2 ^ C.W) ∧ (∃ z, G "r.lt" = [z] ∧ z ≤ 1) ∧
    (∃ z, G "r.eq" = [z] ∧ z ≤ 1) ∧ (∃ z, G "r.t" = [z] ∧ z ≤ 1) ∧
    (∃ z, G "r.hit" = [z] ∧ z ≤ 1) ∧
    (let lenk := ((F "r.lens").drop k).take 1 |>.head?.getD 0
     let keyk := ((F "r.keys").drop (C.L * k)).take C.L
     let vk := ((F "r.vals").drop (C.V * k)).take C.V
     let hit := (decide (kk = lenk) && queryWord C.L (F "r.q") kk == queryWord C.L keyk lenk) &&
       decide (k < cnt) && !(fd != 0)
     G "r.fd" = [(fd != 0 || hit).toNat] ∧
     G "r.a" = if hit then vk ++ (F "r.a").drop C.V else F "r.a") := by
  have hqb' := eq_true hqb
  have hkb' := eq_true hkb
  have hvb' := eq_true hvb
  have hab' := eq_true hab
  have hlb' := eq_true hlb
  have hkW : k < 2 ^ C.W := by omega
  have hqt : (F "r.q").take C.L = F "r.q" := List.take_of_length_le (by omega)
  refine ⟨?G, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6, ?h7, ?h8⟩
  case h1 =>
    simp (maxDischargeDepth := 6) [Node.run, oLt, Ops.Lt, oConst, Const, oKeyEq, KeyEq, oAnd, Ops.And, oAndNot, AndNot, oMux, Mux, oOr, Ops.Or,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, List.lookup, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]
    rfl
  case h2 =>
    intro n n1 n2 n3 n4 n5 n6 n7
    simp [Function.update_apply, n1, n2, n3, n4, n5, n6, n7]
  case h8 =>
    simp [Function.update_apply, Bool.toNat_le, Nat.mod_eq_of_lt hkW, hqt, *]
    constructor
    · congr 1
    have lv : ((F "r.vals").drop (C.V * k) |>.take C.V).length = C.V := by simp; omega
    have la : ((F "r.a").take C.V).length = C.V := by simp; omega
    generalize ((F "r.lens").drop k |>.take 1).head?.getD 0 = lenk
    by_cases e1 : kk = lenk <;>
      by_cases e2 : queryWord C.L (F "r.q") kk =
        queryWord C.L ((F "r.keys").drop (C.L * k) |>.take C.L) lenk <;> by_cases e3 : k < cnt <;>
      by_cases e4 : fd = 0 <;>
      simp only [e2, e3, e4, if_true, if_false, true_imp_iff, false_imp_iff, not_true,
        not_false_iff, imp_false, and_true, and_false, true_and, false_and] <;>
      simp [e1, e2, e3, e4, fit_of_length la, fit_of_length lv]
  all_goals simp [Function.update_apply, Bool.toNat_le, Nat.mod_eq_of_lt hkW, hqt, *]

theorem lookup_mem {q : List Bool} {y : List Bool} :
    ∀ {l : List (List Bool × List Bool)}, List.lookup q l = some y → (q, y) ∈ l
  | [], h => by simp [List.lookup] at h
  | (x, v) :: l, h => by
    by_cases e : q = x
    · subst e; simp [List.lookup] at h; subst h; simp
    · have e' : (q == x) = false := by simp [e]
      simp only [List.lookup, e'] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem ans1_prop (t : List (List Bool × List Bool)) (q : List Bool)
    (hgood : ∀ e ∈ t, e.1.length ≤ C.L ∧ e.2.length = C.V) (k : ℕ) :
    (ans1 C t q k).length = C.V ∧ ∀ x ∈ ans1 C t q k, x ≤ 1 := by
  unfold ans1
  split
  · rename_i y hy
    have := hgood _ (List.mem_of_mem_take (lookup_mem hy))
    simp [this.2]
  · refine ⟨by simp, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; omega

/-- The body of the first scan. -/
def body1 (j : String) : Node := .seq [
      .call oConst [cs C.W, .var j] [] [fr "r.j"],
      .call oLt [cs C.W] [fr "r.j", fr "r.cnt"] [fr "r.lt"],
      .call oKeyEq [cs C.L, cs C.W] [fr "r.q", fr "r.k", frj "r.keys" j C.L, frj "r.lens" j 1]
        [fr "r.eq"],
      .call oAnd [] [fr "r.eq", fr "r.lt"] [fr "r.t"],
      .call oAndNot [] [fr "r.t", fr "r.fd"] [fr "r.hit"],
      .call oMux [cs C.V, cs 1] [fr "r.hit", frj "r.vals" j C.V, fr "r.a"] [fr "r.a"],
      .call oOr [] [fr "r.fd", fr "r.hit"] [fr "r.fd"]]

theorem inv1_step (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (j : String) {F : String → List ℕ} {t : List (List Bool × List Bool)} {q : List Bool}
    (hP : LkPre C F t q) (hG : LkGlob C t q) (k : ℕ) (hk : k < C.Q) (G : String → List ℕ)
    (hI : Inv1 C F t q k G) :
    ∃ G', Node.run (rcircuit C A kA a) kA HB (body1 C j) (bindVar env j k) (Eg C G ++ s.prefixed ap) =
      pure (Eg C G' ++ s.prefixed ap) ∧ Inv1 C F t q (k + 1) G' := by
  obtain ⟨hrest, ⟨z1, h1, hz1⟩, ⟨z2, h2, hz2⟩, ⟨z3, h3, hz3⟩, ⟨z4, h4, hz4⟩, ⟨z5, h5, hz5⟩,
    hfd, ha⟩ := hI
  obtain ⟨hL, hQ, hLans, hVA, -⟩ := wide_facts C hG.wide
  have gq : G "r.q" = fit C.L (bitsToNats q) := by rw [hrest _ (by simp [l1names]), hP.hq]
  have gk : G "r.k" = [q.length] := by rw [hrest _ (by simp [l1names]), hP.hk]
  have gcnt : G "r.cnt" = [t.length] := by rw [hrest _ (by simp [l1names]), hP.hcnt]
  have gkeys : G "r.keys" = (List.range C.Q).flatMap (slotKey C t) := by
    rw [hrest _ (by simp [l1names]), hP.hkeys]
  have glens : G "r.lens" = (List.range C.Q).map (slotLen t) := by
    rw [hrest _ (by simp [l1names]), hP.hlens]
  have gvals : G "r.vals" = (List.range C.Q).flatMap (slotVal C t) := by
    rw [hrest _ (by simp [l1names]), hP.hvals]
  have good1 : ∀ e ∈ t, e.1.length ≤ C.L := fun e he => (hG.good e he).1
  obtain ⟨al, ab⟩ := ans1_prop C t q hG.good k
  have hfd' : (List.lookup q (t.take k)).isSome.toNat ≤ 1 := Bool.toNat_le _
  have hkL : C.L * k + C.L ≤ C.Q * C.L := by
    have := Nat.mul_le_mul_left C.L (show k + 1 ≤ C.Q by omega); rw [Nat.mul_comm C.Q]; linarith
  have hkV : C.V * k + C.V ≤ C.Q * C.V := by
    have := Nat.mul_le_mul_left C.V (show k + 1 ≤ C.Q by omega); rw [Nat.mul_comm C.Q]; linarith
  obtain ⟨G', hrun, hr', hj', hlt', heq', ht', hhit', hlast⟩ :=
    step1 C A kA a G s env j k z1 z2 z3 z4 z5 _ _ _ h1 h2 h3 h4 h5 hfd gcnt gk
      (by rw [gq]; simp) (by rw [gq]; simp)
      (by rw [gkeys, length_flatMap_range _ _ (length_slotKey C t)])
      (by rw [gkeys]; exact bits_flatMap (bits_slotKey C t) _)
      (by rw [glens]; simp)
      (by rw [glens]; intro x hx; simp only [List.mem_map] at hx
          obtain ⟨i, -, rfl⟩ := hx; have := slotLen_lt C t good1 i; omega)
      (by rw [gvals, length_flatMap_range _ _ (length_slotVal C t)])
      (by rw [gvals]; exact bits_flatMap (bits_slotVal C t) _)
      (by rw [ha]; simp [al]; omega)
      (by rw [ha]; intro x hx; simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · exact ab x hx
          · rw [List.eq_of_mem_replicate hx]; omega)
      hz1 hz2 hz3 hz4 hz5 hfd' (by have := hG.tQ; omega) (by have := hG.qL; omega) hk hQ hVA hkL hkV
  refine ⟨G', hrun, ?_, hj', hlt', heq', ht', hhit', ?_⟩
  · intro n hn
    simp only [l1names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hn
    rw [hr' n n1 n2 n3 n4 n5 n6 n7, hrest n (by simp [l1names, n1, n2, n3, n4, n5, n6, n7])]
  obtain ⟨hfd2, ha2⟩ := hlast
  rw [hfd2, ha2]
  clear hfd2 ha2 hrun hr'
  simp only [glens, gkeys, gvals, gk, gq, lens_read _ hk, keys_read C t hk, vals_read C t hk,
    List.head?_cons, Option.getD_some, queryWord_fit hG.qL, lookup_take_succ, gcnt]
  rw [ha]
  cases hlk : List.lookup q (t.take k) with
  | some y => simp [ans1, lookup_take_succ, hlk]
  | none =>
    cases htk : t[k]? with
    | none =>
      have : t.length ≤ k := by simpa using htk
      simp [ans1, lookup_take_succ, hlk, htk, Nat.not_lt.mpr this]
    | some e =>
      have hkt : k < t.length := by
        rcases Nat.lt_or_ge k t.length with h | h
        · exact h
        · simp [List.getElem?_eq_none_iff.mpr h] at htk
      have he : e ∈ t := List.mem_of_getElem? htk
      have hte : t[k] = e := by rw [List.getElem?_eq_getElem hkt] at htk; exact Option.some.inj htk
      have sl : slotLen t k = e.1.length := by simp [slotLen, htk]
      have sk : slotKey C t k = fit C.L (bitsToNats e.1) := by simp [slotKey, htk]
      have sv : slotVal C t k = bitsToNats e.2 := by
        simp only [slotVal, htk]; exact fit_of_length (by simp [(hG.good e he).2])
      rw [sl, sk, sv, queryWord_fit (hG.good e he).1]
      by_cases hq : q = e.1
      · subst hq
        simp [ans1, lookup_take_succ, hlk, htk, hkt, hte]
      · have hq' : (q == e.1) = false := by simp [hq]
        simp [ans1, lookup_take_succ, hlk, htk, hkt, hte, hq, hq']

theorem inv1_zero {F : String → List ℕ} {t : List (List Bool × List Bool)} {q : List Bool}
    (hP : LkPre C F t q) (hG : LkGlob C t q) : Inv1 C F t q 0 F := by
  obtain ⟨-, -, -, hVA, -⟩ := wide_facts C hG.wide
  refine ⟨fun _ _ => rfl, ⟨0, hP.hj, by positivity⟩, ⟨0, hP.hlt, by omega⟩, ⟨0, hP.heq, by omega⟩,
    ⟨0, hP.ht, by omega⟩, ⟨0, hP.hhit, by omega⟩, by simp [hP.hfd], ?_⟩
  rw [hP.ha]
  simp only [ans1, List.take_zero, List.lookup, List.replicate_append_replicate]
  congr 1; omega

theorem run_loop1 (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (j : String) {F : String → List ℕ} {t : List (List Bool × List Bool)} {q : List Bool}
    (hP : LkPre C F t q) (hG : LkGlob C t q) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (.loop j (cs C.Q) (body1 C j)) env
      (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧ Inv1 C F t q C.Q G := by
  rw [Node.run_loop, show (cs C.Q).eval kA env = C.Q from rfl]
  obtain ⟨s', hs', G, rfl, hI⟩ := foldlM_inv (fun s k => Node.run (rcircuit C A kA a) kA HB
      (body1 C j) (bindVar env j k) s)
    (fun k s' => ∃ G, s' = Eg C G ++ s.prefixed ap ∧ Inv1 C F t q k G) _
    ⟨F, rfl, inv1_zero C hP hG⟩ C.Q (by
      rintro k hk _ ⟨G, rfl, hI⟩
      obtain ⟨G', h1, h2⟩ := inv1_step C A kA a s env j hP hG k hk G hI
      exact ⟨_, h1, G', rfl, h2⟩)
  exact ⟨G, hs', hI⟩

theorem forall_le_one_chunks (n : ℕ) (bs : List Bool) : (∀ x ∈ chunks n 1 bs, x ≤ 1) = True :=
  eq_true fun _ h => by have := lt_of_mem_chunks h; omega

theorem forall_lt_two_chunks (n : ℕ) (bs : List Bool) : (∀ x ∈ chunks n 1 bs, x < 2) = True :=
  eq_true fun _ h => lt_of_mem_chunks h

theorem stepU (A : Implementation) (kA : ℕ) (a : Algorithm) (G : String → List ℕ) (s : Store)
    (env : String → ℕ) (hy : (G "r.y").length = C.V) :
    Node.run (rcircuit C A kA a) kA HB (.call oUnif [cs C.V, cs 1] [] [fr "r.y"]) env
      (Eg C G ++ s.prefixed ap) = HB.coins C.V >>= fun c =>
        pure (Eg C (Function.update G "r.y" (chunks C.V 1 c)) ++ s.prefixed ap) := by
  have hd : (G "r.y").drop C.V = [] := List.drop_eq_nil_of_le (by omega)
  simp (maxDischargeDepth := 6) [Node.run, oUnif, Uniform, List.lookup, forall_lt_chunks, forall_le_one_chunks, forall_lt_two_chunks,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]

theorem stepM1 (A : Implementation) (kA : ℕ) (a : Algorithm) (G : String → List ℕ) (s : Store)
    (env : String → ℕ) (fd : ℕ) (hfd : G "r.fd" = [fd]) (hfd1 : fd ≤ 1)
    (ha : (G "r.a").length = C.Lans) (hab : ∀ x ∈ G "r.a", x ≤ 1)
    (hy : (G "r.y").length = C.V) (hyb : ∀ x ∈ G "r.y", x ≤ 1) (hVA : C.V ≤ C.Lans) :
    Node.run (rcircuit C A kA a) kA HB (.call oMux [cs C.V, cs 1] [fr "r.fd", fr "r.a", fr "r.y"]
      [fr "r.a"]) env (Eg C G ++ s.prefixed ap) =
      pure (Eg C (Function.update G "r.a"
        (if fd = 0 then G "r.y" ++ (G "r.a").drop C.V else G "r.a")) ++ s.prefixed ap) := by
  have hab' := eq_true hab
  have hyb' := eq_true hyb
  have la : ((G "r.a").take C.V).length = C.V := by simp; omega
  simp (maxDischargeDepth := 6) [Node.run, oMux, Mux, List.lookup,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]
  have ty : (G "r.y").take C.V = G "r.y" := List.take_of_length_le (by omega)
  split_ifs
  · rw [ty, fit_of_length hy]
  · rw [fit_of_length la, List.take_append_drop]

theorem splice_self (X : List ℕ) (i B : ℕ) (h : i + B ≤ X.length) :
    X.take i ++ (fit B ((X.drop i).take B) ++ X.drop (i + B)) = X := by
  rw [fit_of_length (by simp; omega), show X.drop (i + B) = (X.drop i).drop B by
    rw [List.drop_drop], List.take_append_drop, List.take_append_drop]

/-- The body of the second scan. -/
def body2 (j : String) : Node := .seq [
      .call oConst [cs C.W, .var j] [] [fr "r.j"],
      .call oEqW [cs C.W] [fr "r.j", fr "r.cnt"] [fr "r.eq"],
      .call oAndNot [] [fr "r.eq", fr "r.fd"] [fr "r.wr"],
      .call oMux [cs C.L, cs 1] [fr "r.wr", fr "r.q", frj "r.keys" j C.L] [frj "r.keys" j C.L],
      .call oMux [cs 1, cs C.W] [fr "r.wr", fr "r.k", frj "r.lens" j 1] [frj "r.lens" j 1],
      .call oMux [cs C.V, cs 1] [fr "r.wr", fr "r.y", frj "r.vals" j C.V]
        [frj "r.vals" j C.V]]

theorem step2 (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (j : String) (k : ℕ) (z1 z3 z6 fd cnt kk : ℕ)
    (h1 : F "r.j" = [z1]) (h3 : F "r.eq" = [z3]) (h6 : F "r.wr" = [z6])
    (hfd : F "r.fd" = [fd]) (hcnt : F "r.cnt" = [cnt]) (hk : F "r.k" = [kk])
    (hq : (F "r.q").length = C.L) (hqb : ∀ x ∈ F "r.q", x ≤ 1)
    (hkeys : (F "r.keys").length = C.Q * C.L) (hkb : ∀ x ∈ F "r.keys", x ≤ 1)
    (hlens : (F "r.lens").length = C.Q) (hlb : ∀ x ∈ F "r.lens", x < 2 ^ C.W)
    (hvals : (F "r.vals").length = C.Q * C.V) (hvb : ∀ x ∈ F "r.vals", x ≤ 1)
    (hy : (F "r.y").length = C.V) (hyb : ∀ x ∈ F "r.y", x ≤ 1)
    (hz1 : z1 < 2 ^ C.W) (hz3 : z3 ≤ 1) (hz6 : z6 ≤ 1) (hfd' : fd ≤ 1)
    (hcnt2 : cnt < 2 ^ C.W)
    (hkk : kk < 2 ^ C.W) (hkQ : k < C.Q) (hQW : C.Q < 2 ^ C.W)
    (hkL : C.L * k + C.L ≤ C.Q * C.L) (hkV : C.V * k + C.V ≤ C.Q * C.V) :
    ∃ G, Node.run (rcircuit C A kA a) kA HB (body2 C j) (bindVar env j k)
      (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧
    (∀ n, n ≠ "r.j" → n ≠ "r.eq" → n ≠ "r.wr" → n ≠ "r.keys" → n ≠ "r.lens" → n ≠ "r.vals" →
      G n = F n) ∧
    (∃ z, G "r.j" = [z] ∧ z < 2 ^ C.W) ∧ (∃ z, G "r.eq" = [z] ∧ z ≤ 1) ∧
    (∃ z, G "r.wr" = [z] ∧ z ≤ 1) ∧
    (G "r.keys" = if k = cnt ∧ fd = 0 then
        (F "r.keys").take (C.L * k) ++ F "r.q" ++ (F "r.keys").drop (C.L * k + C.L)
      else F "r.keys") ∧
    (G "r.lens" = if k = cnt ∧ fd = 0 then
        (F "r.lens").take k ++ [kk] ++ (F "r.lens").drop (k + 1)
      else F "r.lens") ∧
    (G "r.vals" = if k = cnt ∧ fd = 0 then
        (F "r.vals").take (C.V * k) ++ F "r.y" ++ (F "r.vals").drop (C.V * k + C.V)
      else F "r.vals") := by
  have hqb' := eq_true hqb
  have hkb' := eq_true hkb
  have hvb' := eq_true hvb
  have hyb' := eq_true hyb
  have hlb' := eq_true hlb
  have hkW : k < 2 ^ C.W := by omega
  have hqt : (F "r.q").take C.L = F "r.q" := List.take_of_length_le (by omega)
  have hyt : (F "r.y").take C.V = F "r.y" := List.take_of_length_le (by omega)
  have hW0 : 0 < 2 ^ C.W := Nat.two_pow_pos _
  refine ⟨?G, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6, ?h7, ?h8⟩
  case h1 =>
    simp (maxDischargeDepth := 6) [body2, Node.run, oEqW, EqW, oConst, Const, oAndNot, AndNot, oMux, Mux,
      forall_fit_lt,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, List.lookup, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]
    rfl
  case h2 =>
    intro n n1 n2 n3 n4 n5 n6
    simp [Function.update_apply, n1, n2, n3, n4, n5, n6]
  all_goals simp [Function.update_apply, Bool.toNat_le, Nat.mod_eq_of_lt hkW, hqt, hyt, *]
  all_goals
    by_cases e1 : cnt = k <;> by_cases e2 : fd = 0 <;>
      simp [e1, e2, splice_self, fit_of_length, hq, hy, eq_comm (a := k), *]

/-- The slot contents after the second scan reached `k`: slot `m` replaced by `X` when the
query was not found. -/
def upd (S : ℕ → List ℕ) (X : List ℕ) (m : ℕ) (b : Bool) (k : ℕ) (i : ℕ) : List ℕ :=
  if i < k ∧ i = m ∧ b = false then X else S i

theorem length_upd {S : ℕ → List ℕ} {X : List ℕ} {B : ℕ} (hS : ∀ i, (S i).length = B)
    (hX : X.length = B) (m : ℕ) (b : Bool) (k i : ℕ) : (upd S X m b k i).length = B := by
  unfold upd; split <;> simp [hS, hX]

theorem block_step (S : ℕ → List ℕ) (X : List ℕ) (B : ℕ) (hS : ∀ i, (S i).length = B)
    (hX : X.length = B) (m : ℕ) (b : Bool) (Q k : ℕ) (hk : k < Q) :
    (if k = m ∧ b = false then
      ((List.range Q).flatMap (upd S X m b k)).take (B * k) ++ X ++
        ((List.range Q).flatMap (upd S X m b k)).drop (B * k + B)
     else (List.range Q).flatMap (upd S X m b k)) =
      (List.range Q).flatMap (upd S X m b (k + 1)) := by
  split_ifs with hc
  · rw [block_write _ B (length_upd hS hX m b k) X hX Q k hk]
    apply List.flatMap_congr
    intro i _
    unfold upd
    by_cases hi : i = k
    · subst hi; simp [hc]
    · rw [if_neg hi]
      by_cases h1 : i < k
      · simp [h1, show i < k + 1 by omega]
      · simp [h1, show ¬ i < k + 1 by omega]
  · apply List.flatMap_congr
    intro i _
    unfold upd
    by_cases hi : i = k
    · subst hi; simp only [lt_irrefl, false_and, if_false, Nat.lt_succ_self, true_and]
      rw [if_neg hc]
    · by_cases h1 : i < k
      · simp [h1, show i < k + 1 by omega]
      · simp [h1, show ¬ i < k + 1 by omega]

/-- The invariant of the second scan after `k` slots, from the contents `G` before it. -/
def Inv2 (G : String → List ℕ) (t : List (List Bool × List Bool)) (q : List Bool) (b : Bool)
    (Y : List ℕ) (k : ℕ) (H : String → List ℕ) : Prop :=
  (∀ n, n ≠ "r.j" → n ≠ "r.eq" → n ≠ "r.wr" → n ≠ "r.keys" → n ≠ "r.lens" → n ≠ "r.vals" →
    H n = G n) ∧
  (∃ z, H "r.j" = [z] ∧ z < 2 ^ C.W) ∧ (∃ z, H "r.eq" = [z] ∧ z ≤ 1) ∧
  (∃ z, H "r.wr" = [z] ∧ z ≤ 1) ∧
  H "r.keys" = (List.range C.Q).flatMap (upd (slotKey C t) (fit C.L (bitsToNats q)) t.length b k) ∧
  H "r.lens" = (List.range C.Q).flatMap
    (upd (fun i => [slotLen t i]) [q.length] t.length b k) ∧
  H "r.vals" = (List.range C.Q).flatMap (upd (slotVal C t) Y t.length b k)

theorem bits_upd {S : ℕ → List ℕ} {X : List ℕ} {c : ℕ} (hS : ∀ i, ∀ x ∈ S i, x ≤ c)
    (hX : ∀ x ∈ X, x ≤ c) (m : ℕ) (b : Bool) (k i : ℕ) : ∀ x ∈ upd S X m b k i, x ≤ c := by
  unfold upd; split
  · exact hX
  · exact hS i

theorem bits_flatMap' {f : ℕ → List ℕ} {c : ℕ} (hf : ∀ i, ∀ x ∈ f i, x ≤ c) (Q : ℕ) :
    ∀ x ∈ (List.range Q).flatMap f, x ≤ c := by
  intro x hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨i, -, hi⟩ := hx
  exact hf i x hi

theorem run_loop2 (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (j : String) {G : String → List ℕ} {t : List (List Bool × List Bool)} {q : List Bool}
    (b : Bool) (Y : List ℕ) (hG : LkGlob C t q)
    (gq : G "r.q" = fit C.L (bitsToNats q)) (gk : G "r.k" = [q.length])
    (gcnt : G "r.cnt" = [t.length]) (gfd : G "r.fd" = [b.toNat])
    (gkeys : G "r.keys" = (List.range C.Q).flatMap (slotKey C t))
    (glens : G "r.lens" = (List.range C.Q).map (slotLen t))
    (gvals : G "r.vals" = (List.range C.Q).flatMap (slotVal C t))
    (gy : G "r.y" = Y) (hY : Y.length = C.V) (hYb : ∀ x ∈ Y, x ≤ 1)
    (gj : ∃ z, G "r.j" = [z] ∧ z < 2 ^ C.W) (geq : ∃ z, G "r.eq" = [z] ∧ z ≤ 1)
    (gwr : ∃ z, G "r.wr" = [z] ∧ z ≤ 1) :
    ∃ H, Node.run (rcircuit C A kA a) kA HB (.loop j (cs C.Q) (body2 C j)) env
      (Eg C G ++ s.prefixed ap) = pure (Eg C H ++ s.prefixed ap) ∧ Inv2 C G t q b Y C.Q H := by
  obtain ⟨hL, hQ, hLans, hVA, -⟩ := wide_facts C hG.wide
  have good1 : ∀ e ∈ t, e.1.length ≤ C.L := fun e he => (hG.good e he).1
  have hS1 : ∀ i, ([slotLen t i] : List ℕ).length = 1 := fun _ => rfl
  have hsl : ∀ i, ∀ x ∈ ([slotLen t i] : List ℕ), x ≤ C.L := by
    intro i x hx; simp at hx; subst hx; exact slotLen_lt C t good1 i
  have hql : ∀ x ∈ ([q.length] : List ℕ), x ≤ C.L := by
    intro x hx; simp at hx; subst hx; exact hG.qL
  rw [Node.run_loop, show (cs C.Q).eval kA env = C.Q from rfl]
  have i0 : Inv2 C G t q b Y 0 G := by
    refine ⟨fun _ _ _ _ _ _ _ => rfl, gj, geq, gwr, ?_, ?_, ?_⟩
    · rw [gkeys]; apply List.flatMap_congr; intro i _; simp [upd]
    · rw [glens, map_eq_flatMap]; apply List.flatMap_congr; intro i _; simp [upd]
    · rw [gvals]; apply List.flatMap_congr; intro i _; simp [upd]
  obtain ⟨s', hs', H, rfl, hI⟩ := foldlM_inv (fun s k => Node.run (rcircuit C A kA a) kA HB
      (body2 C j) (bindVar env j k) s)
    (fun k s' => ∃ H, s' = Eg C H ++ s.prefixed ap ∧ Inv2 C G t q b Y k H) _
    ⟨G, rfl, i0⟩ C.Q (by
      rintro k hk _ ⟨H, rfl, hrest, ⟨z1, h1, hz1⟩, ⟨z3, h3, hz3⟩, ⟨z6, h6, hz6⟩, hk1, hl1, hv1⟩
      have hkL : C.L * k + C.L ≤ C.Q * C.L := by
        have := Nat.mul_le_mul_left C.L (show k + 1 ≤ C.Q by omega); rw [Nat.mul_comm C.Q]; linarith
      have hkV : C.V * k + C.V ≤ C.Q * C.V := by
        have := Nat.mul_le_mul_left C.V (show k + 1 ≤ C.Q by omega); rw [Nat.mul_comm C.Q]; linarith
      have hX1 : (fit C.L (bitsToNats q)).length = C.L := length_fit _ _
      obtain ⟨H', hrun, hr', hj', heq', hwr', hk2, hl2, hv2⟩ :=
        step2 C A kA a H s env j k z1 z3 z6 b.toNat t.length q.length h1 h3 h6
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gfd])
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gcnt])
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gk])
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gq]; simp)
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gq]; simp)
          (by rw [hk1, length_flatMap_range _ _ (length_upd (length_slotKey C t) hX1 _ _ _)])
          (by rw [hk1]; exact bits_flatMap' (bits_upd (bits_slotKey C t) (by simp) _ _ _) _)
          (by rw [hl1, length_flatMap_range _ _ (length_upd hS1 rfl _ _ _)]; simp)
          (by rw [hl1]; intro x hx
              have := bits_flatMap' (bits_upd hsl hql _ _ _) _ x hx; omega)
          (by rw [hv1, length_flatMap_range _ _ (length_upd (length_slotVal C t) hY _ _ _)])
          (by rw [hv1]; exact bits_flatMap' (bits_upd (bits_slotVal C t) hYb _ _ _) _)
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gy, hY])
          (by rw [hrest _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            gy]; exact hYb)
          hz1 hz3 hz6 (Bool.toNat_le _) (by have := hG.tQ; omega) (by have := hG.qL; omega) hk hQ
          hkL hkV
      have hb0 : (b.toNat = 0) = (b = false) := by cases b <;> simp
      refine ⟨_, hrun, H', rfl, fun n n1 n2 n3 n4 n5 n6 => ?_, hj', heq', hwr', ?_, ?_, ?_⟩
      · rw [hr' n n1 n2 n3 n4 n5 n6, hrest n n1 n2 n3 n4 n5 n6]
      · rw [hk2, hk1, hrest _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), gq]
        simp only [hb0]
        exact block_step _ _ _ (length_slotKey C t) hX1 _ _ _ _ hk
      · rw [hl2, hl1]
        simp only [hb0]
        have := block_step _ [q.length] 1 hS1 rfl t.length b C.Q k hk
        simpa using this
      · rw [hv2, hv1, hrest _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), gy]
        simp only [hb0]
        exact block_step _ _ _ (length_slotVal C t) hY _ _ _ _ hk)
  exact ⟨H, hs', hI⟩

theorem stepInc (A : Implementation) (kA : ℕ) (a : Algorithm) (G : String → List ℕ) (s : Store)
    (env : String → ℕ) (c z : ℕ) (hc : G "r.cnt" = [c]) (hc2 : c < 2 ^ C.W)
    (hz : G "r.j" = [z]) :
    Node.run (rcircuit C A kA a) kA HB (.call oInc [cs C.W] [fr "r.cnt"] [fr "r.j"]) env
      (Eg C G ++ s.prefixed ap) =
      pure (Eg C (Function.update G "r.j" [(c + 1) % 2 ^ C.W]) ++ s.prefixed ap) := by
  have hW0 : 0 < 2 ^ C.W := Nat.two_pow_pos _
  simp (maxDischargeDepth := 6) [Node.run, oInc, Inc, List.lookup, Nat.mod_lt,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]

theorem stepMux2 (A : Implementation) (kA : ℕ) (a : Algorithm) (G : String → List ℕ) (s : Store)
    (env : String → ℕ) (c z f : ℕ) (hc : G "r.cnt" = [c]) (hc2 : c < 2 ^ C.W)
    (hz : G "r.j" = [z]) (hz2 : z < 2 ^ C.W) (hf : G "r.fd" = [f]) (hf1 : f ≤ 1) :
    Node.run (rcircuit C A kA a) kA HB (.call oMux [cs 1, cs C.W] [fr "r.fd", fr "r.cnt", fr "r.j"]
      [fr "r.cnt"]) env (Eg C G ++ s.prefixed ap) =
      pure (Eg C (Function.update G "r.cnt" [if f = 0 then z else c]) ++ s.prefixed ap) := by
  have hW0 : 0 < 2 ^ C.W := Nat.two_pow_pos _
  simp (maxDischargeDepth := 6) [Node.run, oMux, Mux, List.lookup, forall_fit_lt,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]
  split_ifs <;> rfl

/-- The table after the lookup of `q` with fresh value `y`. -/
def tab2 (t : List (List Bool × List Bool)) (q y : List Bool) : List (List Bool × List Bool) :=
  match List.lookup q t with
  | some _ => t
  | none => t ++ [(q, y)]

/-- The answer of the lookup of `q` with fresh value `y`. -/
def ansV (t : List (List Bool × List Bool)) (q y : List Bool) : List Bool :=
  match List.lookup q t with
  | some v => v
  | none => y

/-- The names the lookup writes. -/
def lkNames : List String := ["r.j", "r.lt", "r.eq", "r.t", "r.hit", "r.a", "r.fd", "r.y", "r.wr",
  "r.keys", "r.lens", "r.vals", "r.cnt"]

theorem getElem?_append_one {α : Type} (t : List α) (e : α) (i : ℕ) :
    (t ++ [e])[i]? = if i = t.length then some e else t[i]? := by
  rcases Nat.lt_trichotomy i t.length with h | h | h
  · rw [if_neg (by omega), List.getElem?_append_left h]
  · subst h; simp
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by omega)]

theorem lookup_eq_def (j : String) : lookup C j = .seq [.loop j (cs C.Q) (body1 C j),
    .call oUnif [cs C.V, cs 1] [] [fr "r.y"],
    .call oMux [cs C.V, cs 1] [fr "r.fd", fr "r.a", fr "r.y"] [fr "r.a"],
    .loop j (cs C.Q) (body2 C j),
    .call oInc [cs C.W] [fr "r.cnt"] [fr "r.j"],
    .call oMux [cs 1, cs C.W] [fr "r.fd", fr "r.cnt", fr "r.j"] [fr "r.cnt"]] := rfl

theorem run_lookup (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (j : String) {F : String → List ℕ} {t : List (List Bool × List Bool)} {q : List Bool}
    (hP : LkPre C F t q) (hG : LkGlob C t q) :
    ∃ FL : List Bool → String → List ℕ,
      Node.run (rcircuit C A kA a) kA HB (lookup C j) env (Eg C F ++ s.prefixed ap) =
        (HB.coins C.V >>= fun c => pure (Eg C (FL c) ++ s.prefixed ap)) ∧
      ∀ c, c.length = C.V →
        (∀ n, n ∉ lkNames → FL c n = F n) ∧
        FL c "r.keys" = (List.range C.Q).flatMap (slotKey C (tab2 t q c)) ∧
        FL c "r.lens" = (List.range C.Q).map (slotLen (tab2 t q c)) ∧
        FL c "r.vals" = (List.range C.Q).flatMap (slotVal C (tab2 t q c)) ∧
        FL c "r.cnt" = [(tab2 t q c).length] ∧
        FL c "r.a" = bitsToNats (ansV t q c) ++ List.replicate (C.Lans - C.V) 0 ∧
        (∀ n ∈ lkNames, n ≠ "r.keys" → n ≠ "r.lens" → n ≠ "r.vals" → n ≠ "r.cnt" →
          (FL c n).length = (F n).length) := by
  obtain ⟨hL, hQ, hLans, hVA, -⟩ := wide_facts C hG.wide
  obtain ⟨G1, h1run, r1, ⟨z1, gj1, hz1⟩, ⟨z2, glt1, hz2⟩, ⟨z3, geq1, hz3⟩, ⟨z4, gt1, hz4⟩,
    ⟨z5, ghit1, hz5⟩, gfd1, ga1⟩ := run_loop1 C A kA a s env j hP hG
  have tq : t.take C.Q = t := List.take_of_length_le (by have := hG.tQ; omega)
  rw [tq] at gfd1
  set fb := (List.lookup q t).isSome with hfb
  have r1' : ∀ n, n ≠ "r.j" → n ≠ "r.lt" → n ≠ "r.eq" → n ≠ "r.t" → n ≠ "r.hit" → n ≠ "r.a" →
      n ≠ "r.fd" → G1 n = F n := by
    intro n n1 n2 n3 n4 n5 n6 n7; exact r1 n (by simp [l1names, n1, n2, n3, n4, n5, n6, n7])
  have gy1 : G1 "r.y" = List.replicate C.V 0 := by
    rw [r1' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hP.hy]
  obtain ⟨al, ab⟩ := ans1_prop C t q hG.good C.Q
  have la1 : (G1 "r.a").length = C.Lans := by rw [ga1]; simp [al]; omega
  have ab1 : ∀ x ∈ G1 "r.a", x ≤ 1 := by
    rw [ga1]; intro x hx; simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact ab x hx
    · rw [List.eq_of_mem_replicate hx]; omega
  -- the contents after the uniform value and the first multiplexer
  let G2 : List Bool → String → List ℕ := fun c =>
    Function.update (Function.update G1 "r.y" (chunks C.V 1 c)) "r.a"
      (if fb.toNat = 0 then chunks C.V 1 c ++ (G1 "r.a").drop C.V else G1 "r.a")
  have hl2 : ∀ c, ∃ H, Node.run (rcircuit C A kA a) kA HB (.loop j (cs C.Q) (body2 C j)) env
      (Eg C (G2 c) ++ s.prefixed ap) = pure (Eg C H ++ s.prefixed ap) ∧
      Inv2 C (G2 c) t q fb (chunks C.V 1 c) C.Q H := by
    intro c
    have e : ∀ n, n ≠ "r.y" → n ≠ "r.a" → G2 c n = G1 n := by
      intro n n1 n2; simp [G2, Function.update_apply, n1, n2]
    have d : ∀ n, n ≠ "r.y" → n ≠ "r.a" → n ≠ "r.j" → n ≠ "r.lt" → n ≠ "r.eq" → n ≠ "r.t" →
        n ≠ "r.hit" → n ≠ "r.fd" → G2 c n = F n := by
      intro n n1 n2 n3 n4 n5 n6 n7 n8; rw [e n n1 n2, r1' n n3 n4 n5 n6 n7 n2 n8]
    exact run_loop2 C A kA a s env j fb (chunks C.V 1 c) hG
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hq])
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hk])
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hcnt])
      (by rw [e _ (by decide) (by decide), gfd1])
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hkeys])
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hlens])
      (by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hvals])
      (by simp [G2, Function.update_apply]) (by simp) (by simp [forall_le_one_chunks])
      ⟨z1, by rw [e _ (by decide) (by decide), gj1], hz1⟩
      ⟨z3, by rw [e _ (by decide) (by decide), geq1], hz3⟩
      ⟨0, by rw [d _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hP.hwr], by omega⟩
  choose H hH hI2 using hl2
  have hW : t.length + 1 < 2 ^ C.W := by have := hG.tQ; omega
  refine ⟨fun c => Function.update (Function.update (H c) "r.j" [(t.length + 1) % 2 ^ C.W])
    "r.cnt" [if fb.toNat = 0 then (t.length + 1) % 2 ^ C.W else t.length], ?_, ?_⟩
  · rw [lookup_eq_def]
    simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
    rw [h1run, pure_bind, stepU C A kA a G1 s env (by rw [gy1]; simp), bind_assoc]
    congr 1; funext c
    rw [pure_bind, stepM1 C A kA a _ s env fb.toNat (by simp [Function.update_apply, gfd1])
      (Bool.toNat_le _) (by simp [Function.update_apply, la1])
      (by simpa [Function.update_apply] using ab1) (by simp [Function.update_apply])
      (by simp [Function.update_apply, forall_le_one_chunks]) hVA, pure_bind]
    have eG2 : Function.update (Function.update G1 "r.y" (chunks C.V 1 c)) "r.a"
        (if fb.toNat = 0 then (Function.update G1 "r.y" (chunks C.V 1 c)) "r.y" ++
          ((Function.update G1 "r.y" (chunks C.V 1 c)) "r.a").drop C.V
         else (Function.update G1 "r.y" (chunks C.V 1 c)) "r.a") = G2 c := by
      simp [G2, Function.update_apply]
    rw [eG2, hH c, pure_bind]
    obtain ⟨hr2, ⟨zj, hj2, hzj⟩, -⟩ := hI2 c
    have hc2 : H c "r.cnt" = [t.length] := by
      rw [hr2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [G2, Function.update_apply]
      rw [r1' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hP.hcnt]
    have hf2 : H c "r.fd" = [fb.toNat] := by
      rw [hr2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [G2, Function.update_apply, gfd1]
    rw [stepInc C A kA a _ s env t.length zj hc2 (by omega) hj2, pure_bind,
      stepMux2 C A kA a _ s env t.length ((t.length + 1) % 2 ^ C.W) fb.toNat (by simp [Function.update_apply, hc2])
        (by omega) (by simp [Function.update_apply]) (Nat.mod_lt _ (Nat.two_pow_pos _))
        (by simp [Function.update_apply, hf2]) (Bool.toNat_le _), bind_pure]
  · intro c hc
    obtain ⟨hr2, ⟨zj, hj2, hzj⟩, ⟨ze, he2, hze⟩, ⟨zw, hw2, hzw⟩, hk2, hl2', hv2⟩ := hI2 c
    have hY : chunks C.V 1 c = bitsToNats c := chunks_one_of_length hc
    have e2 : ∀ n, n ≠ "r.y" → n ≠ "r.a" → G2 c n = G1 n := by
      intro n n1 n2; simp [G2, Function.update_apply, n1, n2]
    have sk : ∀ i, i < C.Q → upd (slotKey C t) (fit C.L (bitsToNats q)) t.length fb C.Q i =
        slotKey C (tab2 t q c) i := by
      intro i hi
      unfold upd tab2; rw [hfb]
      cases hlk : List.lookup q t with
      | some _ => simp
      | none =>
        simp only [slotKey, getElem?_append_one, Option.isSome_none, and_true, hi, true_and]
        by_cases h : i = t.length <;> simp [h]
    have sl : ∀ i, i < C.Q → upd (fun i => [slotLen t i]) [q.length] t.length fb C.Q i =
        [slotLen (tab2 t q c) i] := by
      intro i hi
      unfold upd tab2; rw [hfb]
      cases hlk : List.lookup q t with
      | some _ => simp
      | none =>
        simp only [slotLen, getElem?_append_one, Option.isSome_none, and_true, hi, true_and]
        by_cases h : i = t.length <;> simp [h]
    have sv : ∀ i, i < C.Q → upd (slotVal C t) (chunks C.V 1 c) t.length fb C.Q i =
        slotVal C (tab2 t q c) i := by
      intro i hi
      unfold upd tab2; rw [hfb]
      cases hlk : List.lookup q t with
      | some _ => simp
      | none =>
        simp only [slotVal, getElem?_append_one, Option.isSome_none, and_true, hi, true_and]
        by_cases h : i = t.length <;> simp [h, hY, fit_bitsToNats hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      simp only [lkNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hn
      simp only [Function.update_apply, n1, n13, if_false]
      rw [hr2 n n1 n3 n9 n10 n11 n12, e2 n n8 n6, r1' n n1 n2 n3 n4 n5 n6 n7]
    · simp only [Function.update_apply, show ("r.keys" = "r.cnt") = False by decide,
        show ("r.keys" = "r.j") = False by decide, if_false]
      rw [hk2]
      exact List.flatMap_congr fun i hi => sk i (List.mem_range.mp hi)
    · simp only [Function.update_apply, show ("r.lens" = "r.cnt") = False by decide,
        show ("r.lens" = "r.j") = False by decide, if_false]
      rw [hl2', map_eq_flatMap]
      exact List.flatMap_congr fun i hi => sl i (List.mem_range.mp hi)
    · simp only [Function.update_apply, show ("r.vals" = "r.cnt") = False by decide,
        show ("r.vals" = "r.j") = False by decide, if_false]
      rw [hv2]
      exact List.flatMap_congr fun i hi => sv i (List.mem_range.mp hi)
    · simp only [Function.update_apply, if_true]
      unfold tab2; rw [hfb]
      cases hlk : List.lookup q t with
      | some _ => simp
      | none => simp [Nat.mod_eq_of_lt hW]
    · simp only [Function.update_apply, show ("r.a" = "r.cnt") = False by decide,
        show ("r.a" = "r.j") = False by decide, if_false]
      rw [hr2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [G2, Function.update_apply, if_true]
      rw [ga1]
      unfold ansV ans1; rw [tq, hfb]
      cases hlk : List.lookup q t with
      | some _ => simp
      | none => simp [hY]
    · intro n hn m1 m2 m3 m4
      simp only [lkNames, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Function.update_apply, hr2, hP.hj, hP.hlt, hP.heq, hP.ht, hP.hhit, hP.ha, hP.hfd,
          hP.hy, hP.hwr, he2, hw2, G2, glt1, gt1, ghit1, gfd1, la1]
      · split_ifs
        · simp [la1]; omega
        · exact la1
      all_goals first | exact absurd rfl m1 | exact absurd rfl m2 | exact absurd rfl m3 |
        exact absurd rfl m4

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof
