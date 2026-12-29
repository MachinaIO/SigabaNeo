import SigabaNeoStd.Circuit.Ports
import SigabaNeoStd.Circuit.Ops.Words
import SigabaNeoStd.Circuit.RenameRun

/-! # Running port operations with a fair-coin handler and no external oracle -/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false

namespace SigabaNeo.Circuit.Ports

open SigabaNeo.Circuit.Ops Cslib

/-- The monad of the reduction's run. -/
abbrev NB := OptionT PMF

theorem runB_bind {α β : Type} (x : NB α) (f : α → NB β) :
    (x >>= f).run = x.run.bind fun o => match o with
      | some a => (f a).run
      | none => PMF.pure none := by
  simp only [OptionT.run_bind, Option.elimM]
  show x.run.bind _ = _
  congr 1; funext o; cases o <;> rfl

theorem runB_pure {α : Type} (a : α) : (pure a : NB α).run = PMF.pure (some a) := rfl
theorem runB_failure {α : Type} : (failure : NB α).run = PMF.pure none := rfl
theorem pmf_bind_congr {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem get_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (sA : Store) (b : String) :
    (Store.get (sW ++ sA.prefixed p) (p ++ b) : m (Array ℕ)) = Store.get sA b := by
  simp only [Store.get, Store.lookup_append_prefixed hW]

theorem readRef_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (κ : ℕ) (sA : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (sW ++ sA.prefixed p) env (r.prefixed p) c : m (List ℕ)) = readRef κ sA env r c := by
  unfold readRef
  simp only [Ref.prefixed]
  rw [get_prefixed' hW]
  rfl

/-- The reduction's handler: fair coins, and no oracle (it has no channel). -/
noncomputable def HB : Handler NB where
  coins n := OptionT.lift (ProbComp.eval (Program.coins n))
  oracle _ _ _ := failure

/-- The zero store of `A`'s buffers. -/
def zeroStore (A : Implementation) (kA : ℕ) : Store :=
  A.buffers.map fun b => (b.name, Array.replicate (b.length.eval kA (A.sizeEnv kA)) 0)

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

theorem HB_coins_zero : HB.coins 0 = (pure [] : NB (List Bool)) := by
  apply OptionT.ext
  show (OptionT.lift (ProbComp.eval (Program.coins 0))).run = PMF.pure (some [])
  simp [OptionT.run_lift, coins_zero, ProbComp.eval_pure]

theorem run_const (w c : ℕ) (r : Ref) (arr : Array ℕ) (buf : Buffer)
    (hl : s.lookup r.buf = some arr) (hb : impl.buffer? r.buf = some buf)
    (hsz : r.idx.eval κ env + 1 ≤ arr.size) (hw : c % 2 ^ w < 2 ^ buf.width.eval κ env) :
    Node.run impl κ HB (.call oConst [.const w, .const c] [] [r]) env s =
      pure (s.put r.buf (setAt arr (r.idx.eval κ env) [c % 2 ^ w])) := by
  simp only [Node.run.eq_1, oConst, Const, Component.env, Component.randAt, pt, par, List.map_cons,
    List.map_nil, List.zip_nil_left, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, HB_coins_zero, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure]
  exact writeRef_eq impl κ s env r [c % 2 ^ w] arr buf hl hb hsz (by simpa using hw)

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
  simp only [Node.run.eq_1, oPW, PortWrite, Component.env, Component.randAt, pt, par, port, elem,
    List.map_cons, List.map_nil, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, readRef_eq κ s env ry _ ay hly hszy, readRef_eq κ s env rk 1 ak hlk hszk,
    List.zip_nil_right, List.zip_nil_left, HB_coins_zero,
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
  simp only [Node.run.eq_1, oLR, LenRegion, Component.env, Component.randAt, pt, par, port, elem,
    List.map_cons, List.map_nil, List.mapM_nil, List.length_nil, List.length_cons,
    guardM, Size.eval, List.zip_cons_cons, List.lookup, String.reduceBEq, decide_true,
    ite_true, pure_bind, List.all_nil, and_self, List.getD_cons_zero,
    List.getD_cons_succ, List.foldlM_cons, List.foldlM_nil, bind_pure, Option.getD_some,
    List.mapM_cons, readRef_eq κ s env rk 1 ak hlk hszk,
    List.zip_nil_right, List.zip_nil_left, HB_coins_zero,
    List.all_cons, List.all_eq_true, decide_eq_true_eq, Bool.and_true]
  simp only [List.forall_mem_cons, and_true, Size.eval, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true, implies_true, ite_true,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true]
  simp only [Component.env, List.zip_cons_cons, List.zip_nil_left, List.lookup, String.reduceBEq,
    Option.getD_some, Bool.cond_false, Bool.cond_true]
  rw [ite_pos' hkb]
  simp only [LawfulFailure.pure_eq, pure_bind]
  exact writeRef_eq impl κ s env r _ ao bo hlo hbo (by simpa using hszo) hwo

end RW
theorem put_append (s t : Store) (b : String) (v : Array ℕ) :
    (s ++ t).put b v = s.put b v ++ t.put b v := by
  simp [Store.put]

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

theorem zeroStore_lookup (A : Implementation) (kA : ℕ) (b : String) :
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

theorem setAt_full (arr : Array ℕ) (xs : List ℕ) (h : xs.length = arr.size) :
    setAt arr 0 xs = xs.toArray := by
  simp [setAt, h]

theorem zip_map_self {α β : Type} (l : List α) (F : α → β) :
    l.zip (l.map F) = l.map fun b => (b, F b) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

end SigabaNeo.Circuit.Ports
