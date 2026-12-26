import SigabaNeoStd.Examples.Regev.ReductionState
import SigabaNeoStd.Examples.Regev.RunLoop

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph Cslib
open RegevPKE (Public rows dim width matrixBits)

theorem input_eq (κ : ℕ) : input κ = List.replicate κ true := by
  simp [input, RegevPKE.input]

/-- The zero store of `A`'s buffers. -/
def zeroStore (A : Implementation) (kA : ℕ) : Store :=
  A.buffers.map fun b => (b.name, Array.replicate (b.length.eval kA (A.sizeEnv kA)) 0)

/-- The zero store of the reduction's own buffers. -/
def ownZero (C : Consts) (kA : ℕ) (env : String → ℕ) : Store :=
  (ownBuffers C C.κ).map fun b => (b.name, Array.replicate (b.length.eval kA env) 0)

theorem ite_pos' {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

/-- Write `xs` at offset `i` of `arr`, as `writeRef` does. -/
def setAt (arr : Array ℕ) (i : ℕ) (xs : List ℕ) : Array ℕ :=
  (arr.toList.take i ++ xs ++ arr.toList.drop (i + xs.length)).toArray

section RW

variable (impl : Implementation) (κ : ℕ) (s : Store) (env : String → ℕ)

theorem writeRef_eq (r : Ref) (xs : List ℕ) (arr : Array ℕ) (buf : Buffer)
    (hl : s.lookup r.buf = some arr) (hb : impl.buffer? r.buf = some buf)
    (hsz : r.idx.eval κ env + xs.length ≤ arr.size)
    (hw : ∀ x ∈ xs, x < 2 ^ buf.width.eval κ env) :
    (writeRef impl κ s env r xs : NB Store) =
      pure (s.put r.buf (setAt arr (r.idx.eval κ env) xs)) := by
  simp only [writeRef, Store.get, hl, hb, guardM, hsz, decide_true, ite_true, pure_bind,
    List.all_eq_true, decide_eq_true_eq, hw, implies_true, setAt]
  rw [write_array _ _ _ hsz, ite_pos' hw]
  simp only [LawfulFailure.pure_eq, pure_bind]

theorem readRef_eq (r : Ref) (c : ℕ) (arr : Array ℕ) (hl : s.lookup r.buf = some arr)
    (hsz : r.idx.eval κ env + c ≤ arr.size) :
    (readRef κ s env r c : NB (List ℕ)) = pure ((arr.toList.drop (r.idx.eval κ env)).take c) := by
  simp only [readRef, Store.get, hl, guardM, hsz, decide_true, ite_true, pure_bind]
  rw [read_array _ _ _ hsz]

theorem HB_coins_zero' : HB.coins 0 = (pure [] : NB (List Bool)) := by
  apply OptionT.ext
  show (OptionT.lift (ProbComp.eval (Program.coins 0))).run = PMF.pure (some [])
  simp [OptionT.run_lift, coins_zero, ProbComp.eval_pure]

theorem run_const (w c : ℕ) (r : Ref) (arr : Array ℕ) (buf : Buffer)
    (hl : s.lookup r.buf = some arr) (hb : impl.buffer? r.buf = some buf)
    (hsz : r.idx.eval κ env + 1 ≤ arr.size) (hw : c % 2 ^ w < 2 ^ buf.width.eval κ env) :
    Node.run impl κ HB (.call oConst [cs w, cs c] [] [r]) env s =
      pure (s.put r.buf (setAt arr (r.idx.eval κ env) [c % 2 ^ w])) := by
  simp only [Node.run.eq_1, oConst, Const, IR.env, IR.randAt, pt, par, List.map_cons,
    List.map_nil, List.zip_nil_left, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, cs, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, HB_coins_zero', and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure]
  exact writeRef_eq impl κ s env r [c % 2 ^ w] arr buf hl hb hsz (by simpa using hw)

theorem run_unif (n w : ℕ) (r : Ref) (arr : Array ℕ) (buf : Buffer)
    (hl : s.lookup r.buf = some arr) (hb : impl.buffer? r.buf = some buf)
    (hsz : r.idx.eval κ env + n ≤ arr.size) (hbw : buf.width.eval κ env = w) :
    Node.run impl κ HB (.call oUnif [cs n, cs w] [] [r]) env s =
      HB.coins (n * w) >>= fun c =>
        pure (s.put r.buf (setAt arr (r.idx.eval κ env) (chunks n w c))) := by
  simp only [Node.run.eq_1, oUnif, Uniform, IR.env, IR.randAt, pt, par, List.map_cons,
    List.map_nil, List.zip_nil_left, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, cs, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some]
  congr 1; funext c
  exact writeRef_eq impl κ s env r _ arr buf hl hb (by simpa using hsz)
    (fun x hx => hbw ▸ lt_of_mem_chunks hx)

theorem run_unpack (n w : ℕ) (ri ro : Ref) (ai ao : Array ℕ) (bo : Buffer)
    (hli : s.lookup ri.buf = some ai) (hszi : ri.idx.eval κ env + n ≤ ai.size)
    (hin : ∀ x ∈ (ai.toList.drop (ri.idx.eval κ env)).take n, x < 2 ^ w)
    (hlo : s.lookup ro.buf = some ao) (hbo : impl.buffer? ro.buf = some bo)
    (hszo : ro.idx.eval κ env + n * w ≤ ao.size) (hbw : bo.width.eval κ env = 1) :
    Node.run impl κ HB (.call oUnpack [cs n, cs w] [ri] [ro]) env s =
      pure (s.put ro.buf (setAt ao (ro.idx.eval κ env)
        (fit (n * w) (bitsToNats (unchunk w ((ai.toList.drop (ri.idx.eval κ env)).take n)))))) := by
  simp only [Node.run.eq_1, oUnpack, Unpack, IR.env, IR.randAt, pt, par, port, List.map_cons,
    List.map_nil, List.zip_nil_left, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, cs, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, readRef_eq κ s env ri n ai hli hszi, List.zip_nil_right, HB_coins_zero',
    List.all_cons, List.all_eq_true, decide_eq_true_eq, Bool.and_true, hin, implies_true]
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, IR.env, List.zip_cons_cons,
    List.zip_nil_left, List.zip_nil_right, Size.eval, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true, hin, implies_true, ite_true,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true]
  rw [ite_pos' hin]
  simp only [LawfulFailure.pure_eq, pure_bind]
  exact writeRef_eq impl κ s env ro
    (fit (n * w) (bitsToNats (unchunk w ((ai.toList.drop (ri.idx.eval κ env)).take n))))
    ao bo hlo hbo (by simpa using hszo)
    (fun x hx => by
      rw [hbw]
      exact (of_eq_true (forall_lt_fit_bitsToNats _ _)) x hx)

/-- What `ParseSample` decodes from the elements `x` and the length elements `l`. -/
def parseRes (m n K N : ℕ) (x l : List ℕ) : List ℕ × List ℕ :=
  parseSample m n K ((natsToBits (fit N x)).take (l.headD 0))

theorem run_parse (m n K N W : ℕ) (ax axl aA ab : Array ℕ) (bA bb : Buffer)
    (hx : s.lookup "r.x" = some ax) (hxs : N ≤ ax.size)
    (hxl : s.lookup "r.xl" = some axl) (hxls : 1 ≤ axl.size)
    (hxb : ∀ x ∈ ax.toList.take N, x < 2 ^ 1) (hxlb : ∀ x ∈ axl.toList.take 1, x < 2 ^ W)
    (hA : s.lookup "r.A" = some aA) (hbA : impl.buffer? "r.A" = some bA)
    (hb : s.lookup "r.b" = some ab) (hbb : impl.buffer? "r.b" = some bb)
    (hszA : (parseRes m n K N (ax.toList.take N) (axl.toList.take 1)).1.length ≤ aA.size)
    (hwA : ∀ x ∈ (parseRes m n K N (ax.toList.take N) (axl.toList.take 1)).1,
      x < 2 ^ bA.width.eval κ env)
    (hszb : (parseRes m n K N (ax.toList.take N) (axl.toList.take 1)).2.length ≤ ab.size)
    (hwb : ∀ x ∈ (parseRes m n K N (ax.toList.take N) (axl.toList.take 1)).2,
      x < 2 ^ bb.width.eval κ env) :
    Node.run impl κ HB (.call oParse [cs m, cs n, cs K, cs N, cs W] [fr "r.x", fr "r.xl"]
        [fr "r.A", fr "r.b"]) env s =
      pure ((s.put "r.A" (setAt aA 0 (parseRes m n K N (ax.toList.take N)
        (axl.toList.take 1)).1)).put "r.b" (setAt ab 0 (parseRes m n K N (ax.toList.take N)
        (axl.toList.take 1)).2)) := by
  have e0 : ∀ r : String, (fr r).idx.eval κ env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have rx := readRef_eq κ s env (fr "r.x") N ax hx (by rw [e0]; simpa using hxs)
  have rxl := readRef_eq κ s env (fr "r.xl") 1 axl hxl (by rw [e0]; simpa using hxls)
  rw [e0] at rx rxl
  simp only [List.drop_zero] at rx rxl
  simp only [Node.run.eq_1, oParse, ParseSample, IR.env, IR.randAt, pt, par, port, elem,
    List.map_cons, List.map_nil, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, cs, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, rx, rxl, List.zip_nil_right, List.zip_nil_left, HB_coins_zero',
    List.all_cons, List.all_eq_true, decide_eq_true_eq, Bool.and_true]
  simp only [List.forall_mem_cons, and_true, Size.eval, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true, implies_true, ite_true,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true]
  rw [ite_pos' ⟨hxb, hxlb⟩]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [show parseSample m n K (List.take ((List.take 1 axl.toList).headD 0)
      (natsToBits (fit N (List.take N ax.toList)))) =
      parseRes m n K N (ax.toList.take N) (axl.toList.take 1) from rfl]
  rw [writeRef_eq impl κ s env (fr "r.A") _ aA bA hA hbA (by rw [e0]; simpa using hszA) hwA,
    pure_bind, writeRef_eq impl κ _ env (fr "r.b") _ ab bb
      (by rw [lookup_put_ne _ _ _ _ (by decide)]; exact hb) hbb (by rw [e0]; simpa using hszb)
      hwb, e0, e0]
  rfl

theorem run_fill (c w L W : Size) (ry rk r rl : Ref) (ay ak ao : Array ℕ) (bo : Buffer)
    (hly : s.lookup ry.buf = some ay) (hszy : ry.idx.eval κ env + L.eval κ env ≤ ay.size)
    (hyb : ∀ x ∈ (ay.toList.drop (ry.idx.eval κ env)).take (L.eval κ env), x < 2 ^ 1)
    (hlk : s.lookup rk.buf = some ak) (hszk : rk.idx.eval κ env + 1 ≤ ak.size)
    (hkb : ∀ x ∈ (ak.toList.drop (rk.idx.eval κ env)).take 1, x < 2 ^ W.eval κ env)
    (hlo : s.lookup r.buf = some ao) (hbo : impl.buffer? r.buf = some bo)
    (hszo : r.idx.eval κ env + c.eval κ env ≤ ao.size)
    (hwo : ∀ x ∈ chunks (c.eval κ env) (w.eval κ env)
      ((natsToBits (fit (L.eval κ env) ((ay.toList.drop (ry.idx.eval κ env)).take (L.eval κ env)))).take
        (((ak.toList.drop (rk.idx.eval κ env)).take 1).headD 0)), x < 2 ^ bo.width.eval κ env) :
    Node.run impl κ HB (.call oPW [c, w, L, W] [ry, rk] [r, rl]) env s =
      (writeRef impl κ (s.put r.buf (setAt ao (r.idx.eval κ env) (chunks (c.eval κ env) (w.eval κ env)
      ((natsToBits (fit (L.eval κ env) ((ay.toList.drop (ry.idx.eval κ env)).take (L.eval κ env)))).take
        (((ak.toList.drop (rk.idx.eval κ env)).take 1).headD 0))))) env rl
        [min (min (((ak.toList.drop (rk.idx.eval κ env)).take 1).headD 0) (L.eval κ env))
          (c.eval κ env * w.eval κ env) % 2 ^ W.eval κ env] : NB Store) := by
  simp only [Node.run.eq_1, oPW, PortWrite, IR.env, IR.randAt, pt, par, port, elem,
    List.map_cons, List.map_nil, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, readRef_eq κ s env ry _ ay hly hszy, readRef_eq κ s env rk 1 ak hlk hszk,
    List.zip_nil_right, List.zip_nil_left, HB_coins_zero',
    List.all_cons, List.all_eq_true, decide_eq_true_eq, Bool.and_true]
  simp only [List.forall_mem_cons, and_true, Size.eval, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true, implies_true, ite_true,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true]
  rw [ite_pos' ⟨hyb, hkb⟩]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [writeRef_eq impl κ s env r _ ao bo hlo hbo (by simpa using hszo) hwo, pure_bind]
  simp [natsToBits, fit]

theorem run_len (c w W : Size) (rk r : Ref) (ak ao : Array ℕ) (bo : Buffer)
    (hlk : s.lookup rk.buf = some ak) (hszk : rk.idx.eval κ env + 1 ≤ ak.size)
    (hkb : ∀ x ∈ (ak.toList.drop (rk.idx.eval κ env)).take 1, x < 2 ^ W.eval κ env)
    (hlo : s.lookup r.buf = some ao) (hbo : impl.buffer? r.buf = some bo)
    (hszo : r.idx.eval κ env + c.eval κ env ≤ ao.size)
    (hwo : ∀ x ∈ (List.range (c.eval κ env)).map (fun i => if i = 0 then
      ((ak.toList.drop (rk.idx.eval κ env)).take 1).headD 0 % 2 ^ w.eval κ env else 0),
      x < 2 ^ bo.width.eval κ env) :
    Node.run impl κ HB (.call oLR [c, w, W] [rk] [r]) env s =
      pure (s.put r.buf (setAt ao (r.idx.eval κ env) ((List.range (c.eval κ env)).map (fun i =>
        if i = 0 then ((ak.toList.drop (rk.idx.eval κ env)).take 1).headD 0 % 2 ^ w.eval κ env
        else 0)))) := by
  simp only [Node.run.eq_1, oLR, LenRegion, IR.env, IR.randAt, pt, par, port, elem,
    List.map_cons, List.map_nil, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, readRef_eq κ s env rk 1 ak hlk hszk,
    List.zip_nil_right, List.zip_nil_left, HB_coins_zero',
    List.all_cons, List.all_eq_true, decide_eq_true_eq, Bool.and_true]
  simp only [List.forall_mem_cons, and_true, Size.eval, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true, implies_true, ite_true,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true]
  simp only [IR.env, List.zip_cons_cons, List.zip_nil_left, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true]
  rw [ite_pos' hkb]
  simp only [LawfulFailure.pure_eq, pure_bind]
  exact writeRef_eq impl κ s env r _ ao bo hlo hbo (by simpa using hszo) hwo

end RW

theorem put_prefixed_fresh (s : Store) (b : String) (hb : Fresh ap b) (v : Array ℕ) :
    (s.prefixed ap).put b v = s.prefixed ap := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ ap ++ e.1 = b := hb.append_ne e.1
    simp only [Store.prefixed, Store.put, List.map_cons, hx, ite_false] at ih ⊢
    rw [ih]

theorem put_append (s t : Store) (b : String) (v : Array ℕ) :
    (s ++ t).put b v = s.put b v ++ t.put b v := by
  simp [Store.put]

/-! ### Values -/

theorem flatMap_flatten' {α β : Type} (g : α → List β) (L : List (List α)) :
    L.flatten.flatMap g = (L.map (·.flatMap g)).flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.flatMap_append, ih]

theorem unchunk_matEntries {m n K : ℕ} (M : RegevPKE.Mat m n K) :
    unchunk K (matEntries M) = matWord M := by
  simp only [unchunk, matEntries, matWord, flatMap_flatten', List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [show (List.ofFn fun x => ZMod.val (M i x)) = (List.ofFn (M i)).map ZMod.val from
    List.map_ofFn.symm]
  simp only [vecWord, List.flatMap_map]
  rfl

theorem length_matWord' {m n K : ℕ} (M : RegevPKE.Mat m n K) :
    (matWord M).length = m * n * K := by
  rw [← unchunk_matEntries, length_unchunk]
  simp [matEntries, List.length_flatten, List.sum_ofFn, Nat.mul_comm]

theorem length_matEntries {m n K : ℕ} (M : RegevPKE.Mat m n K) :
    (matEntries M).length = m * n := by
  simp [matEntries, List.length_flatten, List.sum_ofFn, Nat.mul_comm]

theorem lt_of_mem_matEntries {m n K : ℕ} (M : RegevPKE.Mat m n K) :
    ∀ x ∈ matEntries M, x < 2 ^ K := by
  intro x hx
  simp only [matEntries, List.mem_flatten, List.mem_ofFn] at hx
  obtain ⟨l, ⟨i, rfl⟩, hx⟩ := hx
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨y, ⟨j, rfl⟩, rfl⟩ := hx
  exact ZMod.val_lt _

theorem lt_of_mem_vecVals {m K : ℕ} (v : RegevPKE.Vec m K) :
    ∀ x ∈ (List.ofFn v).map ZMod.val, x < 2 ^ K := by
  intro x hx
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
  exact ZMod.val_lt _

theorem setAt_replicate_full (N : ℕ) (xs : List ℕ) (h : xs.length = N) :
    setAt (Array.replicate N 0) 0 xs = xs.toArray := by
  simp [setAt, h]

theorem setAt_replicate_zero (N : ℕ) (xs : List ℕ) (_h : xs.length ≤ N) :
    setAt (Array.replicate N 0) 0 xs = (xs ++ List.replicate (N - xs.length) 0).toArray := by
  simp [setAt, List.drop_replicate]

theorem setAt_two (N k : ℕ) (xs ys : List ℕ) (hx : xs.length = k) (hy : k + ys.length = N) :
    setAt (setAt (Array.replicate N 0) 0 xs) k ys = (xs ++ ys).toArray := by
  rw [setAt_replicate_zero N xs (by omega)]
  simp only [setAt, List.toList_toArray, List.take_append, hx, Nat.sub_self, List.take_zero,
    List.append_nil, List.drop_append, List.drop_replicate, List.length_replicate]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  simp only [List.nil_append, List.append_assoc]
  rw [show N - k - (k + ys.length - k) = 0 by omega]
  simp

theorem flatMap_const_replicate (l : List ℕ) (L : ℕ) :
    l.flatMap (fun _ => List.replicate L 0) = List.replicate (l.length * L) 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, ih, List.length_cons, List.replicate_append_replicate]
    congr 1
    ring

theorem flatMap_range_first (Q : ℕ) (hQ : 1 ≤ Q) (g : ℕ → List ℕ) (L : ℕ)
    (hg : ∀ i, 1 ≤ i → g i = List.replicate L 0) :
    (List.range Q).flatMap g = g 0 ++ List.replicate ((Q - 1) * L) 0 := by
  obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  rw [show (List.range Q).flatMap (fun a => g a.succ) = (List.range Q).flatMap
      (fun _ => List.replicate L 0) from List.flatMap_congr fun i _ => hg (i + 1) (by omega),
    flatMap_const_replicate]
  simp

theorem map_range_first (Q : ℕ) (hQ : 1 ≤ Q) (g : ℕ → ℕ) (hg : ∀ i, 1 ≤ i → g i = 0) :
    (List.range Q).map g = g 0 :: List.replicate (Q - 1) 0 := by
  obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  simp only [Nat.add_sub_cancel]
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range, Function.comp] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact hg (i + 1) (by omega)

theorem fit_eq_append (n : ℕ) (xs : List ℕ) (h : xs.length ≤ n) :
    fit n xs = xs ++ List.replicate (n - xs.length) 0 := by
  simp only [fit, List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2
  omega

theorem wordIn_bits (N W : ℕ) (w : List Bool) (hN : w.length ≤ N) (hW : N < 2 ^ W) :
    Program.wordIn [(N, 1), (1, W)] w =
      [bitsToNats w ++ List.replicate (N - w.length) 0, [w.length]] := by
  simp only [Program.wordIn, List.map_cons, List.map_nil, List.range_one, Nat.mul_one,
    ite_true, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hk : k < w.length
    · rw [List.getElem_append_left (by simpa using hk)]
      rw [List.take_one_drop_eq_of_lt_length hk]
      simp [bitsToNats, Program.ofBitsBE]
    · rw [List.getElem_append_right (by simpa using hk)]
      rw [List.drop_eq_nil_of_le (by omega)]
      simp [Program.ofBitsBE]
  · rw [min_eq_left hN, Nat.mod_eq_of_lt (by omega)]

/-! ### Stores given by a function on names -/

/-- The store of the buffers `bs`, the buffer named `x` holding `f x`. -/
def byName (bs : List Buffer) (f : String → Array ℕ) : Store := bs.map fun b => (b.name, f b.name)

theorem lookup_byName (bs : List Buffer) (f : String → Array ℕ) (P : Store) (x : String)
    (hx : x ∈ bs.map Buffer.name) : (byName bs f ++ P).lookup x = some (f x) := by
  induction bs with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    simp only [byName, List.map_cons, List.cons_append, List.lookup_cons]
    by_cases h : x = b.name
    · subst h; simp
    · have : (x == b.name) = false := by simpa using h
      simp only [this]
      exact ih (hx.resolve_left h)

theorem put_byName (bs : List Buffer) (f : String → Array ℕ) (x : String) (v : Array ℕ) :
    (byName bs f).put x v = byName bs (Function.update f x v) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [byName, Store.put, List.map_cons, List.map_map] at ih ⊢
    refine congrArg₂ _ ?_ ih
    by_cases h : b.name = x
    · subst h; simp
    · simp [h, Function.update_of_ne h]

theorem put_byName_fresh (bs : List Buffer) (hbs : ∀ b ∈ bs, Fresh ap b.name)
    (f : String → Array ℕ) (x : String) (v : Array ℕ) :
    (byName bs f).put (ap ++ x) v = byName bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hx : ¬ b.name = ap ++ x := (hbs b List.mem_cons_self).ne_append x
    simp only [byName, Store.put, List.map_cons, hx, ite_false] at ih ⊢
    rw [ih fun b hb => hbs b (List.mem_cons_of_mem _ hb)]

section
variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
  (p : Public (rows C.κ) (dim C.κ) (width C.κ))

theorem fresh_own' : ∀ b ∈ ownBuffers C C.κ, Fresh ap b.name := by
  intro b hb
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-- The reduction's own buffers holding `f`, followed by `A`'s store renamed. -/
abbrev own (f : String → Array ℕ) (Z : Store) : Store := byName (ownBuffers C C.κ) f ++ Z.prefixed ap

theorem lookup_own (f : String → Array ℕ) (Z : Store) (x : String)
    (hx : x ∈ (ownBuffers C C.κ).map Buffer.name) : (own C f Z).lookup x = some (f x) :=
  lookup_byName _ f _ x hx

theorem fresh_of_mem {x : String} (hx : x ∈ (ownBuffers C C.κ).map Buffer.name) : Fresh ap x := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact fresh_own' C b hb

theorem put_own (f : String → Array ℕ) (Z : Store) (x : String)
    (hx : x ∈ (ownBuffers C C.κ).map Buffer.name) (v : Array ℕ) :
    (own C f Z).put x v = own C (Function.update f x v) Z := by
  simp only [own, put_append, put_byName, put_prefixed_fresh _ _ (fresh_of_mem C hx)]

theorem lookup_own_pre (f : String → Array ℕ) (Z : Store) (x : String) :
    (own C f Z).lookup (ap ++ x) = Z.lookup x := by
  apply Store.lookup_append_prefixed
  intro e he
  simp only [byName, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact fresh_own' C b hb

theorem put_own_pre (f : String → Array ℕ) (Z : Store) (x : String) (v : Array ℕ) :
    (own C f Z).put (ap ++ x) v = own C f (Z.put x v) := by
  simp only [own, put_append, put_byName_fresh _ (fresh_own' C) f x v, Store.prefixed_put]

theorem buffer?_rgraph_pre (x : String) :
    (rgraph C A kA a).buffer? (ap ++ x) = (A.buffer? x).map (Buffer.prefixed ap) := by
  have h1 : (ownBuffers C C.κ).find? (fun y => y.name == ap ++ x) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simpa using (fresh_own' C y hy).ne_append x
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun y => y.name == ap ++ x) =
      (A.buffers.find? (fun y => y.name == x)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext y
    simp [Buffer.prefixed, Function.comp]
  simp only [Implementation.buffer?, rgraph, List.find?_append, h1, h2, Option.none_or]

theorem buffer?_rgraph_own (x : String) (hx : x ∈ (ownBuffers C C.κ).map Buffer.name) :
    (rgraph C A kA a).buffer? x = (ownBuffers C C.κ).find? (fun y => y.name == x) := by
  have : ((ownBuffers C C.κ).find? (fun y => y.name == x)).isSome := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact List.find?_isSome.mpr ⟨b, hb, by simp⟩
  simp only [Implementation.buffer?, rgraph, List.find?_append]
  cases h : (ownBuffers C C.κ).find? (fun y => y.name == x) with
  | none => simp [h] at this
  | some b => rfl

/-- The width of the reduction's own buffer `x`. -/
def ownWidth (x : String) : ℕ :=
  (((ownBuffers C C.κ).find? (fun y => y.name == x)).map fun b => b.width.eval 0 fun _ => 0).getD 0

theorem own_width_const : ∀ b ∈ ownBuffers C C.κ, ∀ k e, b.width.eval k e = b.width.eval 0 fun _ => 0 := by
  intro b hb k e
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem buffer?_own_width (x : String) (hx : x ∈ (ownBuffers C C.κ).map Buffer.name) (env : String → ℕ) :
    ∃ b, (rgraph C A kA a).buffer? x = some b ∧ b.width.eval kA env = ownWidth C x := by
  rw [buffer?_rgraph_own C A kA a x hx]
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b', hb'⟩ : ∃ b', (ownBuffers C C.κ).find? (fun y => y.name == b.name) = some b' := by
    cases h : (ownBuffers C C.κ).find? (fun y => y.name == b.name) with
    | none => rw [List.find?_eq_none] at h; exact absurd (h b hb) (by simp)
    | some b' => exact ⟨b', rfl⟩
  refine ⟨b', hb', ?_⟩
  simp only [ownWidth, hb', Option.map_some, Option.getD_some]
  exact own_width_const C b' (List.mem_of_find?_eq_some hb') kA env

/-- The length of the reduction's own buffer `x`. -/
def ownLen (x : String) : ℕ :=
  (((ownBuffers C C.κ).find? (fun y => y.name == x)).map fun b => b.length.eval 0 fun _ => 0).getD 0

theorem ownZero_eq (env : String → ℕ) :
    ownZero C kA env = byName (ownBuffers C C.κ) fun x => Array.replicate (ownLen C x) 0 := by
  unfold ownZero byName
  refine List.map_congr_left fun b hb => ?_
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ownLen, ownBuffers, scratch, cbuf, Size.eval]

theorem size_setAt (arr : Array ℕ) (i : ℕ) (xs : List ℕ) :
    (setAt arr i xs).size = min i arr.size + xs.length + (arr.size - (i + xs.length)) := by
  simp [setAt]; omega

section OwnRun

variable (f : String → Array ℕ) (Z : Store) (env : String → ℕ)

theorem writeRef_own (r : Ref) (xs : List ℕ) (hx : r.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hsz : r.idx.eval kA env + xs.length ≤ (f r.buf).size)
    (hw : ∀ y ∈ xs, y < 2 ^ ownWidth C r.buf) :
    (writeRef (rgraph C A kA a) kA (own C f Z) env r xs : NB Store) =
      pure (own C (Function.update f r.buf (setAt (f r.buf) (r.idx.eval kA env) xs)) Z) := by
  obtain ⟨b, hb, hbw⟩ := buffer?_own_width C A kA a r.buf hx env
  rw [writeRef_eq _ _ _ _ r xs (f r.buf) b (lookup_own C f Z _ hx) hb hsz (by rw [hbw]; exact hw),
    put_own C f Z _ hx]

theorem run_const_own (w c : ℕ) (r : Ref) (hx : r.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hsz : r.idx.eval kA env + 1 ≤ (f r.buf).size) (hw : c % 2 ^ w < 2 ^ ownWidth C r.buf) :
    Node.run (rgraph C A kA a) kA HB (.call oConst [cs w, cs c] [] [r]) env (own C f Z) =
      pure (own C (Function.update f r.buf (setAt (f r.buf) (r.idx.eval kA env) [c % 2 ^ w])) Z) := by
  obtain ⟨b, hb, hbw⟩ := buffer?_own_width C A kA a r.buf hx env
  rw [run_const _ _ _ _ w c r (f r.buf) b (lookup_own C f Z _ hx) hb hsz (by rw [hbw]; exact hw),
    put_own C f Z _ hx]

theorem run_unif_own (n w : ℕ) (r : Ref) (hx : r.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hsz : r.idx.eval kA env + n ≤ (f r.buf).size) (hbw : ownWidth C r.buf = w) :
    Node.run (rgraph C A kA a) kA HB (.call oUnif [cs n, cs w] [] [r]) env (own C f Z) =
      HB.coins (n * w) >>= fun c =>
        pure (own C (Function.update f r.buf (setAt (f r.buf) (r.idx.eval kA env) (chunks n w c))) Z) := by
  obtain ⟨b, hb, hbw'⟩ := buffer?_own_width C A kA a r.buf hx env
  rw [run_unif _ _ _ _ n w r (f r.buf) b (lookup_own C f Z _ hx) hb hsz (by rw [hbw', hbw])]
  simp only [put_own C f Z _ hx]

theorem run_unpack_own (n w : ℕ) (ri ro : Ref)
    (hxi : ri.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hxo : ro.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hszi : ri.idx.eval kA env + n ≤ (f ri.buf).size)
    (hin : ∀ x ∈ ((f ri.buf).toList.drop (ri.idx.eval kA env)).take n, x < 2 ^ w)
    (hszo : ro.idx.eval kA env + n * w ≤ (f ro.buf).size) (hbw : ownWidth C ro.buf = 1) :
    Node.run (rgraph C A kA a) kA HB (.call oUnpack [cs n, cs w] [ri] [ro]) env (own C f Z) =
      pure (own C (Function.update f ro.buf (setAt (f ro.buf) (ro.idx.eval kA env)
        (fit (n * w) (bitsToNats (unchunk w (((f ri.buf).toList.drop (ri.idx.eval kA env)).take n))))))
        Z) := by
  obtain ⟨b, hb, hbw'⟩ := buffer?_own_width C A kA a ro.buf hxo env
  rw [run_unpack _ _ _ _ n w ri ro (f ri.buf) (f ro.buf) b (lookup_own C f Z _ hxi) hszi hin
    (lookup_own C f Z _ hxo) hb hszo (by rw [hbw', hbw]), put_own C f Z _ hxo]

theorem run_copy_own (d src : Ref) (c : ℕ) (hxd : d.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hxs : src.buf ∈ (ownBuffers C C.κ).map Buffer.name)
    (hszs : src.idx.eval kA env + c ≤ (f src.buf).size)
    (hszd : d.idx.eval kA env + c ≤ (f d.buf).size)
    (hw : ∀ y ∈ ((f src.buf).toList.drop (src.idx.eval kA env)).take c, y < 2 ^ ownWidth C d.buf) :
    Node.run (rgraph C A kA a) kA HB (.copy d src (cs c)) env (own C f Z) =
      pure (own C (Function.update f d.buf (setAt (f d.buf) (d.idx.eval kA env)
        (((f src.buf).toList.drop (src.idx.eval kA env)).take c))) Z) := by
  rw [Node.run_copy, show (cs c).eval kA env = c from rfl,
    readRef_eq kA _ env src c (f src.buf) (lookup_own C f Z _ hxs) hszs, pure_bind,
    writeRef_own C A kA a f Z env d _ hxd (by
      have : (((f src.buf).toList.drop (src.idx.eval kA env)).take c).length = c := by
        simp; omega
      rw [this]; exact hszd) hw]

theorem run_parse_own (W : ℕ)
    (hxs : C.Nx ≤ (f "r.x").size) (hxls : 1 ≤ (f "r.xl").size)
    (hxb : ∀ x ∈ (f "r.x").toList.take C.Nx, x < 2 ^ 1)
    (hxlb : ∀ x ∈ (f "r.xl").toList.take 1, x < 2 ^ W)
    (hszA : (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx)
      ((f "r.xl").toList.take 1)).1.length ≤ (f "r.A").size)
    (hwA : ∀ x ∈ (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx)
      ((f "r.xl").toList.take 1)).1, x < 2 ^ C.K)
    (hszb : (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx)
      ((f "r.xl").toList.take 1)).2.length ≤ (f "r.b").size)
    (hwb : ∀ x ∈ (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx)
      ((f "r.xl").toList.take 1)).2, x < 2 ^ C.K) :
    Node.run (rgraph C A kA a) kA HB (.call oParse [cs C.m, cs C.n, cs C.K, cs C.Nx, cs W]
        [fr "r.x", fr "r.xl"] [fr "r.A", fr "r.b"]) env (own C f Z) =
      pure (own C (Function.update (Function.update f "r.A" (setAt (f "r.A") 0
        (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx) ((f "r.xl").toList.take 1)).1))
        "r.b" (setAt (f "r.b") 0 (parseRes C.m C.n C.K C.Nx ((f "r.x").toList.take C.Nx)
          ((f "r.xl").toList.take 1)).2)) Z) := by
  have mem : ∀ x ∈ ["r.x", "r.xl", "r.A", "r.b"], x ∈ (ownBuffers C C.κ).map Buffer.name := by
    simp [ownBuffers, scratch, cbuf]
  obtain ⟨bA, hbA, hwA'⟩ := buffer?_own_width C A kA a "r.A" (mem _ (by simp)) env
  obtain ⟨bb, hbb, hwb'⟩ := buffer?_own_width C A kA a "r.b" (mem _ (by simp)) env
  have wA : ownWidth C "r.A" = C.K := by simp [ownWidth, ownBuffers, cbuf, Size.eval]
  have wb : ownWidth C "r.b" = C.K := by simp [ownWidth, ownBuffers, cbuf, Size.eval]
  rw [run_parse _ _ _ _ C.m C.n C.K C.Nx W (f "r.x") (f "r.xl") (f "r.A") (f "r.b") bA bb
    (lookup_own C f Z _ (mem _ (by simp))) hxs (lookup_own C f Z _ (mem _ (by simp))) hxls
    hxb hxlb (lookup_own C f Z _ (mem _ (by simp))) hbA (lookup_own C f Z _ (mem _ (by simp)))
    hbb hszA (by rw [hwA', wA]; exact hwA) hszb (by rw [hwb', wb]; exact hwb),
    put_own C f Z _ (mem _ (by simp)), put_own C _ Z _ (mem _ (by simp))]

theorem run_fill_pre (b : String) (L W : ℕ) (ao : Array ℕ) (bA : Buffer)
    (hszy : L ≤ (f "r.in").size) (hyb : ∀ x ∈ (f "r.in").toList.take L, x < 2 ^ 1)
    (hszk : 1 ≤ (f "r.inl").size) (hkb : ∀ x ∈ (f "r.inl").toList.take 1, x < 2 ^ W)
    (hlo : Z.lookup b = some ao) (hbA : A.buffer? b = some bA)
    (hszo : (lexp A b).eval kA env ≤ ao.size)
    (hwo : ∀ x ∈ chunks ((lexp A b).eval kA env) ((wexp A b).eval kA env)
      ((natsToBits (fit L ((f "r.in").toList.take L))).take (((f "r.inl").toList.take 1).headD 0)),
      x < 2 ^ bA.width.eval kA env) :
    Node.run (rgraph C A kA a) kA HB (.call oPW [lexp A b, wexp A b, cs L, cs W]
        [fr "r.in", fr "r.inl"] [fr (ap ++ b), fr "r.il"]) env (own C f Z) =
      (writeRef (rgraph C A kA a) kA (own C f (Z.put b (setAt ao 0 (chunks ((lexp A b).eval kA env) ((wexp A b).eval kA env)
      ((natsToBits (fit L ((f "r.in").toList.take L))).take
        (((f "r.inl").toList.take 1).headD 0)))))) env (fr "r.il")
        [min (min (((f "r.inl").toList.take 1).headD 0) L)
          ((lexp A b).eval kA env * (wexp A b).eval kA env) % 2 ^ W] : NB Store) := by
  have e0 : ∀ r : String, (fr r).idx.eval kA env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have ecs : ∀ n, (cs n).eval kA env = n := fun _ => rfl
  have mem : ∀ x ∈ ["r.in", "r.inl"], x ∈ (ownBuffers C C.κ).map Buffer.name := by
    simp [ownBuffers, scratch, cbuf]
  have := run_fill (rgraph C A kA a) kA (own C f Z) env (lexp A b) (wexp A b) (cs L) (cs W)
    (fr "r.in") (fr "r.inl") (fr (ap ++ b)) (fr "r.il") (f "r.in") (f "r.inl") ao (bA.prefixed ap)
    (lookup_own C f Z _ (mem _ (by simp [fr]))) (by rw [e0]; simpa [ecs] using hszy)
    (by rw [e0]; simpa [ecs] using hyb) (lookup_own C f Z _ (mem _ (by simp [fr])))
    (by rw [e0]; simpa [ecs] using hszk) (by rw [e0]; simpa [ecs] using hkb)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, lookup_own_pre]; exact hlo)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, buffer?_rgraph_pre, hbA]; rfl)
    (by rw [e0]; simpa [ecs] using hszo)
    (by simp only [e0, ecs, List.drop_zero]; exact hwo)
  rw [this]
  simp only [e0, ecs, List.drop_zero, show (fr (ap ++ b)).buf = ap ++ b from rfl, put_own_pre]

theorem run_len_pre (b : String) (W : ℕ) (ao : Array ℕ) (bA : Buffer)
    (hszk : 1 ≤ (f "r.il").size) (hkb : ∀ x ∈ (f "r.il").toList.take 1, x < 2 ^ W)
    (hlo : Z.lookup b = some ao) (hbA : A.buffer? b = some bA)
    (hszo : (lexp A b).eval kA env ≤ ao.size)
    (hwo : ∀ x ∈ (List.range ((lexp A b).eval kA env)).map (fun i => if i = 0 then
      ((f "r.il").toList.take 1).headD 0 % 2 ^ (wexp A b).eval kA env else 0),
      x < 2 ^ bA.width.eval kA env) :
    Node.run (rgraph C A kA a) kA HB (.call oLR [lexp A b, wexp A b, cs W]
        [fr "r.il"] [fr (ap ++ b)]) env (own C f Z) =
      pure (own C f (Z.put b (setAt ao 0 ((List.range ((lexp A b).eval kA env)).map (fun i =>
        if i = 0 then ((f "r.il").toList.take 1).headD 0 % 2 ^ (wexp A b).eval kA env
        else 0))))) := by
  have e0 : ∀ r : String, (fr r).idx.eval kA env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have ecs : ∀ n, (cs n).eval kA env = n := fun _ => rfl
  have mem : "r.il" ∈ (ownBuffers C C.κ).map Buffer.name := by
    simp [ownBuffers, scratch, cbuf]
  have := run_len (rgraph C A kA a) kA (own C f Z) env (lexp A b) (wexp A b) (cs W)
    (fr "r.il") (fr (ap ++ b)) (f "r.il") ao (bA.prefixed ap)
    (lookup_own C f Z _ mem) (by rw [e0]; simpa [ecs] using hszk) (by rw [e0]; simpa [ecs] using hkb)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, lookup_own_pre]; exact hlo)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, buffer?_rgraph_pre, hbA]; rfl)
    (by rw [e0]; simpa [ecs] using hszo)
    (by simp only [e0, ecs, List.drop_zero]; exact hwo)
  rw [this]
  simp only [e0, ecs, List.drop_zero, show (fr (ap ++ b)).buf = ap ++ b from rfl, put_own_pre]

theorem setAt_replicate_succ (arr : Array ℕ) (k : ℕ) (_h : k + 1 ≤ arr.size) :
    setAt (setAt arr 0 (List.replicate k 1)) k [1] = setAt arr 0 (List.replicate (k + 1) 1) := by
  apply Array.ext'
  simp only [setAt, List.take_zero, List.nil_append, List.toList_toArray, Nat.zero_add,
    List.length_replicate, List.length_cons, List.length_nil, List.take_append, List.drop_append,
    List.take_replicate, List.drop_replicate, List.length_replicate, List.drop_drop]
  simp only [Nat.sub_self, List.take_zero, List.append_nil, min_self, List.replicate_zero,
    List.nil_append, show k + 1 - k = 1 by omega, List.drop_drop, List.replicate_succ',
    List.append_assoc, List.singleton_append]
  congr 1
  simp
theorem run_loop_in (j : String) (hsz : C.κ ≤ (f "r.in").size) :
    Node.run (rgraph C A kA a) kA HB (.loop j (cs C.κ) (.call oConst [cs 1, cs 1] []
      [frj "r.in" j 1])) env (own C f Z) =
      pure (own C (Function.update f "r.in" (setAt (f "r.in") 0 (List.replicate C.κ 1))) Z) := by
  have mem : "r.in" ∈ (ownBuffers C C.κ).map Buffer.name := by simp [ownBuffers, scratch, cbuf]
  have wi : ownWidth C "r.in" = 1 := by simp [ownWidth, ownBuffers, scratch, cbuf, Size.eval]
  have hk : ∀ k ≤ C.κ, (List.range k).foldlM (fun s k => Node.run (rgraph C A kA a) kA HB
      (.call oConst [cs 1, cs 1] [] [frj "r.in" j 1]) (bindVar env j k) s) (own C f Z) =
      pure (own C (Function.update f "r.in" (setAt (f "r.in") 0 (List.replicate k 1))) Z) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldlM_nil, List.replicate_zero]
      have : setAt (f "r.in") 0 [] = f "r.in" := by simp [setAt]
      rw [this, Function.update_eq_self]
    | succ k ih =>
      rw [foldlM_range_succ, ih (by omega), pure_bind]
      have e : (frj "r.in" j 1).idx.eval kA (bindVar env j k) = k := by
        simp [frj, Index.eval, Size.eval, bindVar]
      have eb : (frj "r.in" j 1).buf = "r.in" := rfl
      rw [run_const_own C A kA a _ Z _ 1 1 (frj "r.in" j 1) mem (by
          rw [e]; simp only [frj, Function.update_self, size_setAt]; simp; omega)
          (by rw [eb, wi]; decide), e, eb]
      simp only [frj, Function.update_self, Function.update_idem]
      rw [show 1 % 2 ^ 1 = 1 from rfl, setAt_replicate_succ _ _ (by omega)]
  rw [Node.run_loop, show (cs C.κ).eval kA env = C.κ from rfl]
  exact hk C.κ le_rfl

end OwnRun

/-- The setup before writing the adversary's input. -/
def own13 (j : String) : List Node := [
    .call oParse [cs C.m, cs C.n, cs C.K, cs C.Nx, cs C.W] [fr "r.x", fr "r.xl"]
      [fr "r.A", fr "r.b"],
    .call oUnif [cs C.κ, cs 1] [] [fr "r.pk"],
    .call oUnpack [cs C.m, cs C.K] [fr "r.b"] [frc "r.pk" C.κ],
    .call oConst [cs 1, cs C.bit.toNat] [] [fr "r.bit"],
    .call oConst [cs C.W, cs C.V] [] [fr "r.Vn"],
    .call oConst [cs C.W, cs C.PK] [] [fr "r.PKn"],
    .call oConst [cs C.W, cs C.CT] [] [fr "r.CTn"],
    .call oConst [cs C.W, cs C.κ] [] [fr "r.inl"],
    .loop j (cs C.κ) (.call oConst [cs 1, cs 1] [] [frj "r.in" j 1]),
    .copy (fr "r.keys") (fr "r.pk") (cs C.κ),
    .call oConst [cs C.W, cs C.κ] [] [fr "r.lens"],
    .call oUnpack [cs (C.m * C.n), cs C.K] [fr "r.A"] [fr "r.vals"],
    .call oConst [cs C.W, cs 1] [] [fr "r.cnt"]]

theorem setup_eq (j : String) (ins : List String) :
    setup C A j ins = .seq (own13 C j ++ fillInputs C A ins) := rfl

/-- The reduction's own buffers after the setup, with `il` in `r.il`. -/
def fE (ρ : List Bool) (il : ℕ) : String → Array ℕ := fun x =>
  match ownVal C p ρ il { table := [(ρ, matWord p.1)] } x with
  | some v => v.toArray
  | none => Array.replicate (ownLen C x) 0

theorem lift_bind_congr {α β : Type} (X : PMF α) (F G : α → NB β)
    (h : ∀ x ∈ X.support, F x = G x) : (OptionT.lift X >>= F) = (OptionT.lift X >>= G) := by
  apply OptionT.ext
  rw [runB_bind, runB_bind]
  simp only [OptionT.run_lift]
  show (X.bind fun a => PMF.pure (some a)).bind _ = (X.bind fun a => PMF.pure (some a)).bind _
  rw [PMF.bind_bind, PMF.bind_bind]
  apply pmf_bind_congr
  intro x hx
  simp only [PMF.pure_bind, h x hx]

theorem length_of_mem_seedLaw {κ : ℕ} {ρ : List Bool} (h : ρ ∈ (seedLaw κ).support) :
    ρ.length = κ := by
  simp only [seedLaw, PMF.support_map, Set.mem_image] at h
  obtain ⟨v, -, rfl⟩ := h
  simp

theorem update_foldl (f g : String → Array ℕ) (l : List String) (h : ∀ x, x ∉ l → f x = g x) :
    l.foldl (fun h a => Function.update h a (g a)) f = g := by
  induction l generalizing f with
  | nil => funext x; exact h x (by simp)
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [Function.update_of_ne hxa]
      exact h x (by simp [hxa, hx])

/-- The own buffers the setup writes before the adversary's input. -/
def setNames : List String :=
  ["r.A", "r.b", "r.pk", "r.bit", "r.Vn", "r.PKn", "r.CTn", "r.inl", "r.in", "r.keys", "r.lens",
    "r.vals", "r.cnt"]

theorem fE_default (c : List Bool) (x : String) (h : x ∉ setNames) (hx1 : x ≠ "r.x")
    (hx2 : x ≠ "r.xl") : fE C p c 0 x = Array.replicate (ownLen C x) 0 := by
  simp only [setNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [fE, ownVal, hx1, hx2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    ite_false]
  split_ifs <;> first | rfl | (subst_vars; simp [ownLen, ownBuffers, scratch, cbuf, Size.eval])

set_option maxHeartbeats 2000000 in
theorem run_own13 (f : String → Array ℕ) (Z : Store) (env : String → ℕ) (j : String)
    (hW : WideEnough C) (hL : C.κ ≤ C.L) (hQ : 1 ≤ C.Q)
    (hx : f "r.x" = ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 0
      []).toArray)
    (hxl : f "r.xl" = ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 1
      []).toArray)
    (hz : ∀ x, x ≠ "r.x" → x ≠ "r.xl" → f x = Array.replicate (ownLen C x) 0) :
    Node.runAll (rgraph C A kA a) kA HB (own13 C j) env (own C f Z) =
      OptionT.lift (seedLaw C.κ) >>= fun ρ => pure (own C (fE C p ρ 0) Z) := by
  have hlen : (RegevPKE.instanceWord p).length ≤ C.Nx := instanceWord_length_le p
  have hW' := hW
  unfold WideEnough Consts.Lans Consts.Z at hW'
  have hNxW : C.Nx < 2 ^ C.W := by omega
  have hκW : C.κ < 2 ^ C.W := by omega
  have hVW : C.V < 2 ^ C.W := by omega
  have hPKW : C.PK < 2 ^ C.W := by omega
  have hCTW : C.CT < 2 ^ C.W := by omega
  have h1W : 1 < 2 ^ C.W := by omega
  have hwi := wordIn_bits C.Nx C.W (RegevPKE.instanceWord p) hlen hNxW
  have hX : (bitsToNats (RegevPKE.instanceWord p) ++
      List.replicate (C.Nx - (RegevPKE.instanceWord p).length) 0).take C.Nx =
      bitsToNats (RegevPKE.instanceWord p) ++
        List.replicate (C.Nx - (RegevPKE.instanceWord p).length) 0 :=
    List.take_of_length_le (by simp; omega)
  have hres : parseRes C.m C.n C.K C.Nx (bitsToNats (RegevPKE.instanceWord p) ++
      List.replicate (C.Nx - (RegevPKE.instanceWord p).length) 0)
      [(RegevPKE.instanceWord p).length] = (matEntries p.1, (List.ofFn p.2).map ZMod.val) := by
    simp only [parseRes, List.headD_cons]
    rw [fit_of_length (by simp; omega)]
    simp only [natsToBits, bitsToNats, List.map_append, List.map_map, List.map_replicate]
    rw [List.take_append_of_le_length (by simp)]
    rw [show (fun x => x != 0) ∘ Bool.toNat = id by funext b; cases b <;> rfl, List.map_id]
    simp only [List.length_map, List.take_length]
    exact parseSample_instanceWord p
  have fv : ∀ x, x ≠ "r.x" → x ≠ "r.xl" → ∀ N, ownLen C x = N → f x = Array.replicate N 0 :=
    fun x h1 h2 N hN => by rw [hz x h1 h2, hN]
  have fA := fv "r.A" (by decide) (by decide) (C.m * C.n) (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fb := fv "r.b" (by decide) (by decide) C.m (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fpk := fv "r.pk" (by decide) (by decide) C.PK (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fbit := fv "r.bit" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fVn := fv "r.Vn" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fPKn := fv "r.PKn" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fCTn := fv "r.CTn" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have finl := fv "r.inl" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fin := fv "r.in" (by decide) (by decide) C.κ (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fkeys := fv "r.keys" (by decide) (by decide) (C.Q * C.L)
    (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have flens := fv "r.lens" (by decide) (by decide) C.Q (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fvals := fv "r.vals" (by decide) (by decide) (C.Q * C.V)
    (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have fcnt := fv "r.cnt" (by decide) (by decide) 1 (by simp [ownLen, ownBuffers, cbuf, Size.eval])
  have vA : setAt (Array.replicate (C.m * C.n) 0) 0 (matEntries p.1) = (matEntries p.1).toArray :=
    setAt_replicate_full _ _ (length_matEntries _)
  have vb : setAt (Array.replicate C.m 0) 0 ((List.ofFn p.2).map ZMod.val) =
      ((List.ofFn p.2).map ZMod.val).toArray :=
    setAt_replicate_full _ _ (by simp [Consts.m])
  have tm : List.take C.m ((List.ofFn p.2).map ZMod.val) = (List.ofFn p.2).map ZMod.val :=
    List.take_of_length_le (by simp [Consts.m])
  have tmn : List.take (C.m * C.n) (matEntries p.1) = matEntries p.1 :=
    List.take_of_length_le (by rw [length_matEntries]; rfl)
  simp only [own13, Node.runAll_cons, Node.runAll_nil]
  rw [run_parse_own C A kA a _ _ _ C.W, pure_bind, run_unif_own C A kA a _ _ _ C.κ 1 (fr "r.pk")]
  simp only [bind_assoc, pure_bind, Nat.mul_one]
  rw [show HB.coins C.κ = OptionT.lift (seedLaw C.κ) by
    show OptionT.lift (ProbComp.eval (Program.coins C.κ)) = _
    rw [eval_coins]; rfl]
  apply lift_bind_congr
  intro c hc
  have hc := length_of_mem_seedLaw hc
  have vpk : setAt (setAt (Array.replicate C.PK 0) 0 (chunks C.κ 1 c)) C.κ
      (fit (C.m * C.K) (bitsToNats (unchunk C.K ((List.ofFn p.2).map ZMod.val)))) =
      (bitsToNats (pkWord c p.2)).toArray := by
    have e : unchunk C.K ((List.ofFn p.2).map ZMod.val) = vecWord p.2 := (vecWord_eq_unchunk p.2).symm
    rw [chunks_one_of_length hc, e, fit_of_length (by simp [Consts.m, Consts.K]),
      setAt_two _ _ _ _ (by simp [hc]) (by simp [Consts.PK, Consts.m, Consts.K]),
      bitsToNats_append, pkWord]
  rw [run_unpack_own C A kA a _ _ _ C.m C.K (fr "r.b") (frc "r.pk" C.κ), pure_bind]
  rw [run_const_own C A kA a _ _ _ 1 C.bit.toNat (fr "r.bit"), pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W C.V (fr "r.Vn"), pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W C.PK (fr "r.PKn"), pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W C.CT (fr "r.CTn"), pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W C.κ (fr "r.inl"), pure_bind]
  rw [run_loop_in C A kA a _ _ _ j, pure_bind]
  rw [run_copy_own C A kA a _ _ _ (fr "r.keys") (fr "r.pk") C.κ, pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W C.κ (fr "r.lens"), pure_bind]
  rw [run_unpack_own C A kA a _ _ _ (C.m * C.n) C.K (fr "r.A") (fr "r.vals"), pure_bind]
  rw [run_const_own C A kA a _ _ _ C.W 1 (fr "r.cnt"), bind_pure]
  rotate_left
  all_goals try (simp [ownBuffers, scratch, cbuf, fr, frc]; done)
  all_goals try (simp [ownWidth, ownBuffers, scratch, cbuf, fr, frc, Size.eval]; done)
  all_goals simp only [fr, frc, frj, Function.update_apply, String.reduceEq, ite_true, ite_false,
    hx, hxl, Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add,
    Function.update_self]
  all_goals try simp only [hwi, List.getD_cons_zero, List.getD_cons_succ, hX, List.take_succ_cons,
    List.take_zero, hres, List.drop_zero]
  all_goals try simp only [fA, fb, fpk, fbit, fVn, fPKn, fCTn, finl, fin, fkeys, flens, fvals, fcnt,
    vA, vb, List.toList_toArray, tm, tmn]
  all_goals try simp only [vpk]
  all_goals try (simp [size_setAt, lt_of_mem_matEntries, lt_of_mem_vecVals, ownWidth, ownBuffers,
    scratch, cbuf, Size.eval, Consts.PK, length_matEntries, Consts.m, Consts.n, Consts.K,
    Consts.V] <;> omega)
  all_goals try (intro x hx; first
    | exact lt_of_mem_matEntries p.1 x (List.mem_of_mem_take hx)
    | exact lt_of_mem_matEntries p.1 x hx
    | exact lt_of_mem_vecVals p.2 x (List.mem_of_mem_take hx)
    | exact lt_of_mem_vecVals p.2 x hx
    | (simp only [List.mem_append, List.mem_replicate] at hx
       rcases hx with hx | ⟨-, rfl⟩
       · exact lt_of_mem_bitsToNats hx
       · decide))
  all_goals try (simp only [Array.size_replicate, Consts.V, matrixBits, Consts.m, Consts.n,
      Consts.K]; exact Nat.le_mul_of_pos_left _ hQ)
  all_goals try (simp only [Array.size_replicate]; exact le_trans hL (Nat.le_mul_of_pos_left _ hQ))
  all_goals try (simp [pkWord, hc]; done)
  all_goals try (intro y hy; have := lt_of_mem_bitsToNats (List.mem_of_mem_take hy)
                 simp [ownWidth, ownBuffers, cbuf, Size.eval]; omega)
  refine congrArg pure (congrArg (fun g => own C g Z) ?_)
  simp only [Function.update_idem]
  have one : ∀ v : ℕ, setAt (Array.replicate 1 0) 0 [v] = #[v] := fun v => by simp [setAt]
  have hQ' : C.Q * C.L - C.κ = (C.L - C.κ) + (C.Q - 1) * C.L := by
    obtain ⟨Q, hQe⟩ : ∃ Q, C.Q = Q + 1 := ⟨C.Q - 1, by omega⟩
    rw [hQe, Nat.succ_mul, Nat.add_sub_cancel]; omega
  have hQV : C.Q * C.V - C.V = (C.Q - 1) * C.V := by
    obtain ⟨Q, hQe⟩ : ∃ Q, C.Q = Q + 1 := ⟨C.Q - 1, by omega⟩
    rw [hQe, Nat.succ_mul, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have lmw : (matWord p.1).length = C.V := length_matWord' p.1
  have ecnt : setAt (Array.replicate 1 0) 0 [1 % 2 ^ C.W] = fE C p c 0 "r.cnt" := by
    simp only [fE, ownVal, String.reduceEq, ite_true, ite_false, one, Nat.mod_eq_of_lt h1W]
    rfl
  have evals : setAt (Array.replicate (C.Q * C.V) 0) 0
      (fit (C.m * C.n * C.K) (bitsToNats (unchunk C.K (matEntries p.1)))) = fE C p c 0 "r.vals" := by
    simp only [fE, ownVal, String.reduceEq, ite_true, ite_false]
    rw [flatMap_range_first C.Q hQ _ C.V (fun i hi => by
      simp [slotVal, List.getElem?_eq_none (show [(c, matWord p.1)].length ≤ i by simp; omega)])]
    simp only [slotVal, List.getElem?_cons_zero]
    have e : unchunk C.K (matEntries p.1) = matWord p.1 := unchunk_matEntries p.1
    rw [e, fit_of_length (by simp [lmw]; rfl), fit_of_length (by simp [lmw]),
      setAt_replicate_zero _ _ (by simp [lmw]; exact Nat.le_mul_of_pos_left _ hQ)]
    simp only [length_bitsToNats, lmw, hQV]
  have elens : setAt (Array.replicate C.Q 0) 0 [C.κ % 2 ^ C.W] = fE C p c 0 "r.lens" := by
    simp only [fE, ownVal, String.reduceEq, ite_true, ite_false]
    rw [map_range_first C.Q hQ _ (fun i hi => by
      simp [slotLen, List.getElem?_eq_none (show [(c, matWord p.1)].length ≤ i by simp; omega)])]
    rw [setAt_replicate_zero _ _ (by simp; omega)]
    simp [slotLen, hc, Nat.mod_eq_of_lt hκW]
  have ekeys : setAt (Array.replicate (C.Q * C.L) 0) 0 (List.take C.κ (bitsToNats (pkWord c p.2))) =
      fE C p c 0 "r.keys" := by
    simp only [fE, ownVal, String.reduceEq, ite_true, ite_false]
    rw [flatMap_range_first C.Q hQ _ C.L (fun i hi => by
      simp [slotKey, List.getElem?_eq_none (show [(c, matWord p.1)].length ≤ i by simp; omega)])]
    have tk : List.take C.κ (bitsToNats (pkWord c p.2)) = bitsToNats c := by
      simp [pkWord, bitsToNats, ← hc]
    rw [tk, setAt_replicate_zero _ _ (by simp [hc]; exact le_trans hL (Nat.le_mul_of_pos_left _ hQ))]
    simp only [slotKey, List.getElem?_cons_zero, length_bitsToNats, hc, hQ']
    rw [fit_eq_append _ _ (by simp [hc]; exact hL)]
    simp [hc, List.replicate_append_replicate]
  have fEv : ∀ x v, ownVal C p c 0 { table := [(c, matWord p.1)] } x = some v →
      fE C p c 0 x = v.toArray := fun x v h => by simp only [fE, h]
  have eA : (matEntries p.1).toArray = fE C p c 0 "r.A" := (fEv _ _ (by simp [ownVal])).symm
  have eb : ((List.ofFn p.2).map ZMod.val).toArray = fE C p c 0 "r.b" :=
    (fEv _ _ (by simp [ownVal])).symm
  have epk : (bitsToNats (pkWord c p.2)).toArray = fE C p c 0 "r.pk" :=
    (fEv _ _ (by simp [ownVal])).symm
  have ebit : setAt (Array.replicate 1 0) 0 [C.bit.toNat % 2 ^ 1] = fE C p c 0 "r.bit" := by
    rw [fEv "r.bit" [C.bit.toNat] (by simp [ownVal]), one]
    cases C.bit <;> rfl
  have eVn : setAt (Array.replicate 1 0) 0 [C.V % 2 ^ C.W] = fE C p c 0 "r.Vn" := by
    rw [fEv "r.Vn" [C.V] (by simp [ownVal]), one, Nat.mod_eq_of_lt hVW]
  have ePKn : setAt (Array.replicate 1 0) 0 [C.PK % 2 ^ C.W] = fE C p c 0 "r.PKn" := by
    rw [fEv "r.PKn" [C.PK] (by simp [ownVal]), one, Nat.mod_eq_of_lt hPKW]
  have eCTn : setAt (Array.replicate 1 0) 0 [C.CT % 2 ^ C.W] = fE C p c 0 "r.CTn" := by
    rw [fEv "r.CTn" [C.CT] (by simp [ownVal]), one, Nat.mod_eq_of_lt hCTW]
  have einl : setAt (Array.replicate 1 0) 0 [C.κ % 2 ^ C.W] = fE C p c 0 "r.inl" := by
    rw [fEv "r.inl" [C.κ] (by simp [ownVal]), one, Nat.mod_eq_of_lt hκW]
  have ein : setAt (Array.replicate C.κ 0) 0 (List.replicate C.κ 1) = fE C p c 0 "r.in" := by
    rw [fEv "r.in" (List.replicate C.κ 1) (by simp [ownVal]), setAt_replicate_full _ _ (by simp)]
  rw [ecnt, evals, elens, ekeys, ein, einl, eCTn, ePKn, eVn, ebit, epk, eb, eA]
  refine update_foldl f (fE C p c 0) setNames fun x hxm => ?_
  by_cases hx1 : x = "r.x"
  · subst hx1
    rw [hx, fEv "r.x" ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 0 [])
      (by simp [ownVal])]
  by_cases hx2 : x = "r.xl"
  · subst hx2
    rw [hxl, fEv "r.xl" ((Program.wordIn [(C.Nx, 1), (1, C.W)] (RegevPKE.instanceWord p)).getD 1 [])
      (by simp [ownVal])]
  rw [hz x hx1 hx2, fE_default C p c x hxm hx1 hx2]

theorem zeroStore_lookup (b : String) :
    (zeroStore A kA).lookup b =
      (A.buffer? b).map fun buf => Array.replicate (buf.length.eval kA (A.sizeEnv kA)) 0 := by
  unfold zeroStore Implementation.buffer?
  induction A.buffers with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : b = x.name
    · subst h; simp
    · have h1 : (b == x.name) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (x.name == b) = false := beq_eq_false_iff_ne.mpr fun e => h e.symm
      simp only [h1, h2, ih]

theorem ownLen_mem : ∀ b ∈ ownBuffers C C.κ, ownLen C b.name = b.length.eval 0 fun _ => 0 := by
  intro b hb
  have h := ownZero_eq C 0 (fun _ => 0)
  unfold ownZero byName at h
  have h2 := (List.map_inj_left.mp h) b hb
  simp only [Prod.mk.injEq, true_and] at h2
  have h3 := congrArg Array.size h2
  simp only [Array.size_replicate] at h3
  exact h3.symm

theorem E_eq (ρ : List Bool) (il : ℕ) :
    E C p ρ il { table := [(ρ, matWord p.1)] } = byName (ownBuffers C C.κ) (fE C p ρ il) := by
  unfold E byName
  refine List.map_congr_left fun b hb => ?_
  simp only [fE]
  split <;> rename_i h <;> simp only [h, ownLen_mem C b hb]

theorem fE_il (ρ : List Bool) (il : ℕ) :
    Function.update (fE C p ρ 0) "r.il" #[il] = fE C p ρ il := by
  funext x
  by_cases h : x = "r.il"
  · subst h; simp [fE, ownVal]
  · rw [Function.update_of_ne h]
    simp only [fE, ownVal, h, ite_false]

theorem initStore_rgraph :
    (rgraph C A kA a).initStore kA ["r.x", "r.xl"] (redInputs C p) =
      ((ownZero C kA (A.sizeEnv kA)).put "r.x" ((redInputs C p).getD 0 #[])).put "r.xl"
        ((redInputs C p).getD 1 #[]) ++ (zeroStore A kA).prefixed ap := by
  have h1 : Fresh ap "r.x" := by decide
  have h2 : Fresh ap "r.xl" := by decide
  have hz : (A.buffers.map (Buffer.prefixed ap)).map (fun b => (b.name,
      Array.replicate (b.length.eval kA ((rgraph C A kA a).sizeEnv kA)) 0)) =
      (zeroStore A kA).prefixed ap := by
    simp only [zeroStore, Store.prefixed, List.map_map]
    rfl
  unfold Implementation.initStore
  rw [show (rgraph C A kA a).buffers = ownBuffers C C.κ ++ A.buffers.map (Buffer.prefixed ap)
    from rfl, List.map_append, hz]
  simp only [redInputs, Program.wordIn, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.getD_cons_zero,
    List.getD_cons_succ, put_append, put_prefixed_fresh _ _ h1, put_prefixed_fresh _ _ h2]
  rfl

theorem rgraph_buffers :
    (rgraph C A kA a).buffers = ownBuffers C C.κ ++ A.buffers.map (Buffer.prefixed ap) := rfl

theorem HB_coins_zero : HB.coins 0 = (pure [] : NB (List Bool)) := by
  apply OptionT.ext
  show (OptionT.lift (ProbComp.eval (Program.coins 0))).run = PMF.pure (some [])
  simp [OptionT.run_lift, coins_zero, ProbComp.eval_pure]

/-! ### The adversary's inputs -/

theorem setAt_full (arr : Array ℕ) (xs : List ℕ) (h : xs.length = arr.size) :
    setAt arr 0 xs = xs.toArray := by
  simp [setAt, h]

theorem zip_map_self {α β : Type} (l : List α) (F : α → β) :
    l.zip (l.map F) = l.map fun b => (b, F b) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- The buffer `b` of `A` holds an array of its declared length. -/
def SizeOK (Z : Store) (b : String) : Prop :=
  ∃ arr, Z.lookup b = some arr ∧ arr.size = (lexp A b).eval kA (A.sizeEnv kA)

theorem sizeOK_put (Z : Store) (b b' : String) (v : Array ℕ) (hb : SizeOK A kA Z b)
    (hb' : SizeOK A kA Z b') (hv : v.size = (lexp A b).eval kA (A.sizeEnv kA)) :
    SizeOK A kA (Z.put b v) b' := by
  obtain ⟨arr, h1, -⟩ := hb
  obtain ⟨arr', h1', h2'⟩ := hb'
  by_cases e : b' = b
  · subst e; exact ⟨v, by rw [Store.lookup_put, ite_pos' rfl, h1]; rfl, hv⟩
  · exact ⟨arr', by simp only [Store.lookup_put, e, ite_false, h1'], h2'⟩

theorem fit_get (b : String) (x : Array ℕ)
    (h : (match A.buffer? b with
      | some buf => x.size == buf.length.eval kA (A.sizeEnv kA) &&
          x.toList.all (· < 2 ^ buf.width.eval kA (A.sizeEnv kA))
      | none => false) = true) :
    ∃ bA, A.buffer? b = some bA ∧ x.size = bA.length.eval kA (A.sizeEnv kA) ∧
      ∀ y ∈ x.toList, y < 2 ^ bA.width.eval kA (A.sizeEnv kA) := by
  cases hb : A.buffer? b with
  | none => rw [hb] at h; cases h
  | some bA =>
    rw [hb] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨bA, rfl, h.1, h.2⟩

theorem lexp_of (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    lexp A b = bA.length := by simp [lexp, h]

theorem wexp_of (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    wexp A b = bA.width := by simp [wexp, h]

theorem sizeOK_zero (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    SizeOK A kA (zeroStore A kA) b :=
  ⟨_, by rw [zeroStore_lookup, h]; rfl, by simp [lexp_of A b bA h]⟩

/-- The value `LenRegion` writes into `b`. -/
def lenVal (il : ℕ) (b : String) : List ℕ :=
  (List.range ((lexp A b).eval kA (A.sizeEnv kA))).map fun k =>
    if k = 0 then il % 2 ^ (wexp A b).eval kA (A.sizeEnv kA) else 0

theorem run_lens (f : String → Array ℕ) (il : ℕ) (hil : f "r.il" = #[il]) (hilW : il < 2 ^ C.W)
    (bs : List String)
    (hfit : ∀ b ∈ bs, ∃ bA, A.buffer? b = some bA ∧
      ∀ y ∈ lenVal A kA il b, y < 2 ^ bA.width.eval kA (A.sizeEnv kA)) :
    ∀ Z : Store, (∀ b ∈ bs, SizeOK A kA Z b) →
    Node.runAll (rgraph C A kA a) kA HB
        (bs.map fun b => .call oLR [lexp A b, wexp A b, cs C.W] [fr "r.il"] [fr (ap ++ b)])
        (A.sizeEnv kA) (own C f Z) =
      pure (own C f (bs.foldl (fun s b => s.put b (lenVal A kA il b).toArray) Z)) := by
  induction bs with
  | nil => intro Z _; simp
  | cons b bs ih =>
    intro Z hZ
    obtain ⟨bA, hbA, hw⟩ := hfit b (List.mem_cons_self ..)
    obtain ⟨ao, hao, hsz⟩ := hZ b (List.mem_cons_self ..)
    have hv : (lenVal A kA il b).length = ao.size := by simp [lenVal, hsz]
    have e1 : ((f "r.il").toList.take 1).headD 0 = il := by simp [hil]
    rw [List.map_cons, Node.runAll_cons,
      run_len_pre C A kA a f Z (A.sizeEnv kA) b C.W ao bA (by simp [hil])
        (by simp [hil]; exact hilW) hao hbA (by omega) (by rw [e1]; exact hw)]
    rw [e1, show (List.range ((lexp A b).eval kA (A.sizeEnv kA))).map (fun i =>
        if i = 0 then il % 2 ^ (wexp A b).eval kA (A.sizeEnv kA) else 0) = lenVal A kA il b
        from rfl, setAt_full _ _ hv, pure_bind, List.foldl_cons]
    refine ih (fun b' hb' => hfit b' (List.mem_cons_of_mem _ hb')) _ fun b' hb' => ?_
    exact sizeOK_put A kA Z b b' _ (hZ b (List.mem_cons_self ..))
      (hZ b' (List.mem_cons_of_mem _ hb')) (by simp [lenVal])

theorem shapes_cons (b : String) (bs : List String) :
    Program.shapes A kA (b :: bs) =
      ((lexp A b).eval kA (A.sizeEnv kA), (wexp A b).eval kA (A.sizeEnv kA)) ::
        Program.shapes A kA bs := rfl

theorem shapes_eq' (bs : List String) :
    Program.shapes A kA bs =
      bs.map fun b => ((lexp A b).eval kA (A.sizeEnv kA), (wexp A b).eval kA (A.sizeEnv kA)) := rfl

theorem fE_r_il (ρ : List Bool) (il : ℕ) : fE C p ρ il "r.il" = #[il] := by
  simp [fE, ownVal]

theorem fE_r_in (ρ : List Bool) (il : ℕ) :
    fE C p ρ il "r.in" = (List.replicate C.κ 1).toArray := by
  simp [fE, ownVal]

theorem fE_r_inl (ρ : List Bool) (il : ℕ) : fE C p ρ il "r.inl" = #[C.κ] := by
  simp [fE, ownVal]

theorem run_fillInputs (ρ : List Bool) (hW : WideEnough C) (ins : List String)
    (hfit : A.inputsFit kA ins
      ((Program.wordIn (Program.shapes A kA ins) (input C.κ)).map List.toArray) = true) :
    Node.runAll (rgraph C A kA a) kA HB (fillInputs C A ins)
        (A.sizeEnv kA) (own C (fE C p ρ 0) (zeroStore A kA)) =
      pure (own C (fE C p ρ (ilOf ins (Program.shapes A kA ins) C.κ))
        (A.initStore kA ins ((Program.wordIn (Program.shapes A kA ins) (input C.κ)).map
          List.toArray))) := by
  have hW' := hW
  unfold WideEnough at hW'
  have hκW : C.κ < 2 ^ C.W := by omega
  cases ins with
  | nil => simp [fillInputs, ilOf, Program.shapes]; rfl
  | cons b0 bs =>
    rw [input_eq] at hfit ⊢
    set n0 := (lexp A b0).eval kA (A.sizeEnv kA) with hn0
    set w0 := (wexp A b0).eval kA (A.sizeEnv kA) with hw0
    set il := min C.κ (n0 * w0) with hil
    have hilW : il < 2 ^ C.W := lt_of_le_of_lt (Nat.min_le_left _ _) hκW
    have hlen : (List.replicate C.κ true).length = C.κ := List.length_replicate
    -- the fit of the inputs
    simp only [Implementation.inputsFit, shapes_cons, Program.wordIn, List.map_cons,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hlen] at hfit
    obtain ⟨hf0, hfs⟩ := hfit
    obtain ⟨bA0, hbA0, hsz0, hwid0⟩ := fit_get A kA b0 _ hf0
    rw [shapes_eq' A kA bs, List.map_map, List.map_map, zip_map_self, List.all_map,
      List.all_eq_true] at hfs
    have hfs' : ∀ b ∈ bs, ∃ bA, A.buffer? b = some bA ∧
        ∀ y ∈ lenVal A kA il b, y < 2 ^ bA.width.eval kA (A.sizeEnv kA) := by
      intro b hb
      obtain ⟨bA, hbA, -, hw⟩ := fit_get A kA b _ (hfs b hb)
      exact ⟨bA, hbA, fun y hy => hw y (by simpa [lenVal] using hy)⟩
    have hilOf : ilOf (b0 :: bs) (Program.shapes A kA (b0 :: bs)) C.κ = il := by
      simp only [ilOf, shapes_cons, List.zip_cons_cons]; rfl
    rw [hilOf]
    simp only [fillInputs, shapes_cons, Node.runAll_cons]
    have hval : chunks ((lexp A b0).eval kA (A.sizeEnv kA)) ((wexp A b0).eval kA (A.sizeEnv kA))
        ((natsToBits (fit C.κ ((fE C p ρ 0 "r.in").toList.take C.κ))).take
          (((fE C p ρ 0 "r.inl").toList.take 1).headD 0)) =
        chunks n0 w0 (List.replicate C.κ true) := by
      rw [fE_r_in, fE_r_inl]
      simp [natsToBits, fit, List.take_append, List.take_replicate]; rfl
    have hlen0 : (chunks n0 w0 (List.replicate C.κ true)).length =
        (Array.replicate (bA0.length.eval kA (A.sizeEnv kA)) 0).size := by
      simp [chunks, hn0, lexp_of A b0 bA0 hbA0]
    rw [run_fill_pre C A kA a (fE C p ρ 0) (zeroStore A kA) (A.sizeEnv kA) b0
      C.κ C.W (Array.replicate (bA0.length.eval kA (A.sizeEnv kA)) 0) bA0
      (by simp [fE_r_in]) (by simp [fE_r_in, List.take_replicate, List.mem_replicate])
      (by simp [fE_r_inl]) (by simp [fE_r_inl]; exact hκW)
      (by rw [zeroStore_lookup, hbA0]; rfl) hbA0 (by simp [lexp_of A b0 bA0 hbA0])
      (by rw [hval]; exact hwid0), hval, setAt_full _ _ hlen0, fE_r_inl,
      show ((#[C.κ].toList.take 1).headD 0) = C.κ from rfl,
      Nat.min_self, Nat.mod_eq_of_lt hilW,
      writeRef_own C A kA a (fE C p ρ 0) _ (A.sizeEnv kA) (fr "r.il") [il]
        (by simp [ownBuffers, scratch, cbuf, fr]) (by simp [fE_r_il, fr, Index.eval, Size.eval])
        (by simp [ownWidth, ownBuffers, scratch, cbuf, fr, Size.eval]; exact hilW), pure_bind]
    rw [show (fr "r.il").buf = "r.il" from rfl, fE_r_il,
      show (fr "r.il").idx.eval kA (A.sizeEnv kA) = 0 by simp [fr, Index.eval, Size.eval],
      setAt_full _ _ (by simp), fE_il]
    rw [shapes_eq' A kA bs]
    have hsz0' : SizeOK A kA (zeroStore A kA) b0 := sizeOK_zero A kA b0 bA0 hbA0
    rw [run_lens C A kA a (fE C p ρ il) il (fE_r_il C p ρ il) hilW bs hfs' _ fun b hb => by
      obtain ⟨bA, hbA, -⟩ := hfs' b hb
      exact sizeOK_put A kA _ b0 b _ hsz0' (sizeOK_zero A kA b bA hbA)
        (by simp [chunks, hn0])]
    congr 2
    unfold Implementation.initStore
    simp only [Program.wordIn, List.map_cons, List.zip_cons_cons, List.foldl_cons, List.map_map,
      zip_map_self, List.foldl_map, Function.comp_def, List.length_replicate]
    rfl

end

/-- Part 2: the setup decodes the instance, draws the seed, and leaves the encoding of the initial
game state followed by the adversary's initial store. -/
theorem setupGoal : SetupGoal := by
  intro C A kA a p hW hL hQ hfit
  have henv : (rgraph C A kA a).sizeEnv kA = A.sizeEnv kA := rfl
  rw [henv, initStore_rgraph, ownZero_eq, put_byName, put_byName, setup_eq, Node.run_seq,
    Node.runAll_append]
  rw [run_own13 C A kA a p _ _ _ (jv A) hW hL hQ (by simp [redInputs, Program.wordIn])
    (by simp [redInputs, Program.wordIn])
    (fun x h1 h2 => by simp [Function.update_apply, h1, h2])]
  rw [bind_assoc]
  apply lift_bind_congr
  intro ρ _
  rw [pure_bind, run_fillInputs C A kA a p ρ hW a.inputs hfit, encS, E_eq]
  rfl

end SigabaNeo.Examples.Regev.Red
