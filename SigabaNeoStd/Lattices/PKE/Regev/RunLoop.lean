import SigabaNeoStd.Lattices.PKE.Regev.RunLaw

/-!
# Copy loops of the Regev circuit

Encryption and decryption first copy the framed bits of their input into buffers, one element per
round of a parallel loop (`.parallel i n (.copy dst[i] src[B + 2 i] 1)`). `run_parallel_copy`
gives the store such a loop leaves.

The tactic `regev_run [facts]` runs the straight-line part of a circuit on an explicit store by
`simp`, using the given arithmetic facts to discharge the bounds checks.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit Cslib
open Regev.Math (Zq Vec Mat Cipher Coins unif errors dim width rows noise)

/-! ### Stores -/

theorem lookup_put_self (s : Store) (b : String) (a : Array ℕ) (h : (s.lookup b).isSome) :
    (s.put b a).lookup b = some a := by
  induction s with
  | nil => simp at h
  | cons p s ih =>
    obtain ⟨c, v⟩ := p
    by_cases hc : c = b
    · subst hc; simp [Store.put]
    · have hb : (b == c) = false := by simp [Ne.symm hc]
      simp only [List.lookup, hb] at h
      simp only [Store.put, List.map_cons, hc, ite_false, List.lookup, hb] at ih ⊢
      exact ih h

theorem lookup_put_ne (s : Store) (b c : String) (a : Array ℕ) (h : c ≠ b) :
    (s.put b a).lookup c = s.lookup c := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨d, v⟩ := p
    by_cases hd : d = b
    · subst hd
      have : (c == d) = false := by simp [h]
      simp [Store.put, List.lookup, this] at ih ⊢
      exact ih
    · simp only [Store.put, List.map_cons, hd, ite_false, List.lookup] at ih ⊢
      split <;> simp_all

theorem put_put (s : Store) (b : String) (a a' : Array ℕ) : (s.put b a).put b a' = s.put b a' := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨d, v⟩ := p
    simp only [Store.put, List.map_cons] at ih ⊢
    by_cases hd : d = b <;> simp [hd, ih]

/-! ### Loops -/

variable {n₀ : Type → Type} [Monad n₀] [LawfulMonad n₀]

theorem foldlM_range_succ {β : Type} (f : β → ℕ → OptionT n₀ β) (k : ℕ) (s : β) :
    (List.range (k + 1)).foldlM f s = (List.range k).foldlM f s >>= fun t => f t k := by
  rw [List.range_succ, List.foldlM_append]
  simp

/-- The store a copy loop leaves. -/
theorem run_parallel_copy (impl : Implementation) (κ : ℕ) (H : Handler (OptionT n₀)) (env : String → ℕ)
    (s : Store) (i : String) (n B : Size) (db sb : String)
    (hB' : (fun k => B.eval κ (bindVar env i k)) = fun _ => B.eval κ env) (hne : sb ≠ db)
    (hdb : (s.lookup db).isSome) (hsb : (s.lookup sb).isSome)
    (hw' : (fun k => (impl.buffer? db).map (fun b => b.width.eval κ (bindVar env i k))) =
      fun _ => some 1)
    (hpos : 0 < n.eval κ env) (hN : n.eval κ env ≤ ((s.lookup db).getD #[]).size)
    (hsize : B.eval κ env + 2 * n.eval κ env ≤ ((s.lookup sb).getD #[]).size)
    (hbit : ∀ k < n.eval κ env, ((s.lookup sb).getD #[])[B.eval κ env + 2 * k]! < 2) :
    Node.run impl κ H (.parallel i n (.copy { buf := db, idx := { base := 0, terms := [(i, 1)] } }
        { buf := sb, idx := { base := B, terms := [(i, 2)] } } 1)) env s =
      @pure (OptionT n₀) (@Applicative.toPure _ (@Monad.toApplicative _ OptionT.instMonad)) _
        (s.put db ((((List.range (n.eval κ env)).map fun k =>
        ((s.lookup sb).getD #[])[B.eval κ env + 2 * k]!) ++
          ((s.lookup db).getD #[]).toList.drop (n.eval κ env)).toArray)) := by
  have hB : ∀ k, B.eval κ (bindVar env i k) = B.eval κ env := fun k => congrFun hB' k
  have hw : ∀ k, (impl.buffer? db).map (fun b => b.width.eval κ (bindVar env i k)) = some 1 :=
    fun k => congrFun hw' k
  clear hB' hw'
  set N := n.eval κ env
  set x := (s.lookup sb).getD #[]
  set a := (s.lookup db).getD #[]
  set Bv := B.eval κ env
  have hx : s.lookup sb = some x := by
    simp only [x]; cases h : s.lookup sb <;> simp_all
  have ha : s.lookup db = some a := by
    simp only [a]; cases h : s.lookup db <;> simp_all
  let arr : ℕ → Array ℕ := fun k => (((List.range k).map fun j => x[Bv + 2 * j]!) ++
    a.toList.drop k).toArray
  let T : ℕ → Store := fun k => if k = 0 then s else s.put db (arr k)
  have hT0 : arr 0 = a := by simp [arr]
  have hTl : ∀ k, (T k).lookup db = some (arr k) := by
    intro k
    by_cases hk : k = 0
    · simp [T, hk, hT0, ha]
    · simp only [T, hk, ite_false]; exact lookup_put_self _ _ _ hdb
  have hTx : ∀ k, (T k).lookup sb = some x := by
    intro k
    by_cases hk : k = 0
    · simp [T, hk, hx]
    · simp only [T, hk, ite_false]; rw [lookup_put_ne _ _ _ _ hne, hx]
  have hTp : ∀ k y, (T k).put db y = s.put db y := by
    intro k y
    by_cases hk : k = 0
    · simp [T, hk]
    · simp only [T, hk, ite_false]; exact put_put _ _ _ _
  have hsizeArr : ∀ k ≤ N, (arr k).size = a.size := by
    intro k hk
    simp [arr]; omega
  have step : ∀ k < N, Node.run impl κ H (.copy { buf := db, idx := { base := 0, terms := [(i, 1)] } }
      { buf := sb, idx := { base := B, terms := [(i, 2)] } } 1) (bindVar env i k) (T k) =
      pure (T (k + 1)) := by
    intro k hk
    obtain ⟨bd, hbd, hbw⟩ : ∃ bd, impl.buffer? db = some bd ∧
        bd.width.eval κ (bindVar env i k) = 1 := by
      have := hw k
      cases h : impl.buffer? db <;> simp_all
    have hik : bindVar env i k i = k := by simp [bindVar]
    simp only [Node.run, readRef, writeRef, Store.get, hTl, hTx, hbd, Index.eval, hB, hik,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, guardM]
    have h1 : Bv + 2 * k + 1 ≤ x.size := by omega
    have h2 : k + 1 ≤ (arr k).size := by rw [hsizeArr k hk.le]; omega
    simp only [bind_assoc, pure_bind]
    simp only [Nat.zero_add, Nat.add_zero, Nat.one_mul, List.range_one, List.map_cons,
      List.map_nil, h1, decide_true, ite_true, pure_bind, List.length_cons, List.length_nil,
      h2, List.all_cons, List.all_nil, hbw, Bool.and_true, hbit k hk, pow_one]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.add_zero,
      hTp]
    congr 1
    simp only [T, Nat.add_one_ne_zero, ite_false]
    congr 1
    simp only [arr, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray, List.append_assoc]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      simp only [List.length_set, List.length_append, List.length_map, List.length_range,
        List.length_drop, Array.length_toList] at h1
      rw [List.getElem_set]
      split
      · rename_i hj
        subst hj
        simp
      · rename_i hj
        rw [List.getElem_append, List.getElem_append]
        split
        · rename_i hj'
          rfl
        · rename_i hj'
          simp only [List.length_map, List.length_range, not_lt] at hj'
          have : j ≠ k := Ne.symm hj
          simp only [List.length_map, List.length_range, List.getElem_drop, Array.getElem_toList]
          obtain ⟨t, rfl⟩ : ∃ t, j = k + 1 + t := ⟨j - k - 1, by omega⟩
          simp only [show k + 1 + t - k = t + 1 by omega, List.singleton_append,
            List.getElem_cons_succ, List.getElem_drop, Array.getElem_toList]
          congr 1
          omega
  have loop : ∀ k ≤ N, (List.range k).foldlM (fun s k => Node.run impl κ H
      (.copy { buf := db, idx := { base := 0, terms := [(i, 1)] } }
        { buf := sb, idx := { base := B, terms := [(i, 2)] } } 1) (bindVar env i k) s) s =
      pure (T k) := by
    intro k hk
    induction k with
    | zero => simp [T]
    | succ k ih =>
      rw [foldlM_range_succ, ih (by omega), pure_bind, step k (by omega)]
  rw [Node.run]
  rw [loop N le_rfl]
  have hN0 : N ≠ 0 := by omega
  simp [T, hN0, arr]

/-- The elements of a bit string read as a port of width `1` are bits. -/
@[simp] theorem chunks_one_getElem!_lt (n : ℕ) (bs : List Bool) (i : ℕ) :
    (chunks n 1 bs).toArray[i]! < 2 := by
  by_cases h : i < n
  · rw [getElem!_pos (chunks n 1 bs).toArray i (by simpa using h)]
    have := lt_of_mem_chunks (n := n) (w := 1) (bs := bs) (List.getElem_mem (l := chunks n 1 bs)
      (n := i) (by simpa using h))
    simpa using this
  · rw [getElem!_neg (chunks n 1 bs).toArray i (by simpa using h)]
    decide

@[simp] theorem chunks_one_getElem!_lt' (n : ℕ) (bs : List Bool) (i : ℕ) :
    (chunks n 1 bs)[i]! < 2 := by
  have := chunks_one_getElem!_lt n bs i
  rwa [List.getElem!_toArray] at this

@[simp] theorem chunks_one_getElem?_getD_le (n : ℕ) (bs : List Bool) (i : ℕ) :
    (chunks n 1 bs)[i]?.getD 0 ≤ 1 := by
  have := chunks_one_getElem!_lt' n bs i
  rw [getElem!_def] at this
  cases h : (chunks n 1 bs)[i]? <;> simp_all

/-- Side conditions of `regev_run`: lengths and sizes, then linear arithmetic. -/
macro "regev_disch" : tactic => `(tactic| first
  | (simp only [List.size_toArray, Array.size_replicate, List.length_append, List.length_take,
      List.length_replicate, List.length_map, List.length_range, length_chunks, length_fit,
      length_frameBits, length_natsToBits, length_bitsToNats, length_unchunk, List.length_drop,
      List.toList_toArray, Array.toList_replicate, List.length_cons,
      List.length_nil, le_refl, Nat.le_add_right, Nat.zero_add, Nat.add_zero]; done)
  | (simp only [List.size_toArray, Array.size_replicate, List.length_append, List.length_take,
      List.length_replicate, List.length_map, List.length_range, length_chunks, length_fit,
      length_frameBits, length_natsToBits, length_bitsToNats, length_unchunk, List.length_drop,
      List.toList_toArray, Array.toList_replicate, List.length_cons,
      List.length_nil]; omega))

/-- Run the straight-line part of a circuit on an explicit store. -/
syntax "regev_run" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| regev_run) => `(tactic| regev_run [])
  | `(tactic| regev_run [$ts,*]) => `(tactic| simp (config := { maxSteps := 2000000 }) only [$ts,*, Node.runAll, Node.run.eq_1, Node.run.eq_2, Node.run.eq_6, Node.run.eq_9,
  bindVar, List.toList_toArray, allLt_chunks, beq_self_eq_true, Store.put,
  List.foldl_cons, List.foldl_nil, not_false_eq_true, Option.isSome_some, chunks_one_getElem!_lt, chunks_one_getElem!_lt', readRef, writeRef,
  Store.get, Store.put, guardM, Program.handler, buffer?_eq, regev_buffers, Size.eval, Index.eval,
  Component.env, Component.randAt, Uniform, CBD, MatVec, TMatVec, MaskDot, Decrypt, Pack, Unpack, Frame, pt,
  List.lookup, List.find?_cons, List.find?_nil, List.zip, List.zipWith, List.map, List.mapM_nil,
  List.mapM_cons, List.foldlM_cons, List.foldlM_nil, toNat?_zero, widthAt, env_d, env_K, env_m,
  env_eta, env_P, env_S, env_C, par, port, elem, List.getD_cons_zero, List.getD_cons_succ,
  length_chunks, forall_lt_chunks, forall_lt_chunks_decide, forall_lt_bitsToNats, ↓List.all_eq_true, ↓decide_eq_true_eq,
  List.length, wordIn_single, write_array, write_array', write_array_zero, read_array,
  read_array_zero, Array.toList_replicate, Array.size_replicate, List.sum_nil, List.sum_cons,
  List.all_nil, List.all_cons, Bool.and_true, Bool.true_and, decide_true, ite_true, pure_bind,
  bind_pure, bind_assoc, Nat.zero_add, Nat.add_zero, String.reduceBEq, String.reduceEq,
  Option.getD_some, Bool.cond_true, Bool.cond_false, Option.map_some, Nat.mul_one, Nat.one_mul,
  le_refl, and_self, List.take_zero, List.drop_zero, List.nil_append, List.append_nil,
  List.drop_replicate, Nat.sub_self, List.replicate_zero, map_pure, OptionT.lift_pure,
  Nat.reduceLT, dite_true, ↓reduceDIte, ↓reduceIte, List.size_toArray, List.length_append,
  List.length_take, List.length_replicate, List.not_mem_nil, false_implies, implies_true,
  forall_const, List.mem_cons, forall_eq_or_imp, true_and, and_true, List.length_map,
  List.length_range, query_eq_queryW, List.toList_toArray, length_fit, length_frameBits,
  length_natsToBits, length_bitsToNats, length_unchunk, List.headD_cons, Nat.add_sub_cancel_left,
  List.take_append, List.drop_append, List.take_of_length_le, List.zipWith_cons_cons,
  List.zipWith_nil_left, List.zipWith_nil_right, List.foldl_cons, List.foldl_nil,
  List.drop_of_length_le, Nat.le_add_right, Nat.sub_zero, List.take_nil, List.drop_nil,
  coins_zero, ProbOracleComp.sample_pure, Nat.add_sub_of_le, List.forall_mem_append, forall_lt_map_mod,
  forall_lt_map_cbd, toNat_lt_two_pow_one, forall_lt_fit_bitsToNats,
  shapes_gin, shapes_ein, shapes_din, shapes_kout, shapes_eout, shapes_dout])

end SigabaNeo.Lattices.PKE.Regev
