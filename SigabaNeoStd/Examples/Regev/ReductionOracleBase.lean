import SigabaNeoStd.Examples.Regev.ReductionState
import SigabaNeoStd.Examples.Regev.RunLoop

/-!
# The replaced oracle nodes: stores and single steps

Shared tools of the proof of `Red.OracleGoal` (`SigabaNeoStd.Examples.Regev.ReductionOracle`):

* `Eg C F`: the reduction's own part of the store with the contents `F name` (a list of elements)
  in each own buffer; `E C p ρ il st` is `Eg C (fE ...)`. Reading and writing an own buffer of
  `Eg C F ++ s.prefixed ap` reads and updates `F` (`readRef_Eg`, `writeRef_Eg`).
* Laws of the monad `NB` of deterministic computations (`det`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph Cslib
open RegevPKE (Public rows dim width matrixBits)

/-! ### Sizes -/

theorem beq_const {a : Size} {n : ℕ} (h : (a == Size.const n) = true) : a = Size.const n := by
  cases a
  case const k =>
    have : (Size.const k == Size.const n) = (k == n) := rfl
    rw [this] at h; simp at h; rw [h]
  all_goals exact absurd h (Bool.false_ne_true ∘ Eq.trans rfl)

theorem eval_plus (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.plus a b).eval κ env = a.eval κ env + b.eval κ env := by
  unfold Size.plus
  split
  · rename_i h; rw [beq_const h]; simp [Size.eval]
  · split
    · rename_i h; rw [beq_const h]; simp [Size.eval]
    · rfl

theorem eval_times (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.times a b).eval κ env = a.eval κ env * b.eval κ env := by
  unfold Size.times
  split
  · rename_i h
    rw [Bool.or_eq_true] at h
    rcases h with h | h <;> rw [beq_const h] <;> simp [Size.eval]
  · split
    · rename_i h; rw [beq_const h]; simp [Size.eval]
    · split
      · rename_i h; rw [beq_const h]; simp [Size.eval]
      · rfl

theorem eval_foldl_plus (κ : ℕ) (env : String → ℕ) (xs : List Size) (a : Size) :
    (xs.foldl Size.plus a).eval κ env = a.eval κ env + (xs.map (·.eval κ env)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, eval_plus]; ring

theorem eval_sum (κ : ℕ) (env : String → ℕ) (xs : List Size) :
    (Size.sum xs).eval κ env = (xs.map (·.eval κ env)).sum := by
  simp [Size.sum, eval_foldl_plus, Size.eval]

/-! ### Own buffers -/

variable (C : Consts)

/-- The names of the reduction's own buffers. -/
def ownNames : List String := (ownBuffers C C.κ).map (·.name)

/-- The own part of the store with contents `F`. -/
def Eg (F : String → List ℕ) : Store :=
  (ownBuffers C C.κ).map fun b => (b.name, (F b.name).toArray)

theorem fresh_own : ∀ b ∈ ownBuffers C C.κ, Fresh ap b.name := by
  intro b hb
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem fresh_ownNames {b : String} (hb : b ∈ ownNames C) : Fresh ap b := by
  simp only [ownNames, List.mem_map] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  exact fresh_own C x hx

theorem fresh_Eg (F : String → List ℕ) : ∀ e ∈ Eg C F, Fresh ap e.1 := by
  intro e he
  simp only [Eg, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact fresh_own C b hb

private theorem lookup_map_own (F : String → List ℕ) (P : Store) {b : String} :
    ∀ l : List Buffer, b ∈ l.map (·.name) →
      ((l.map fun x => (x.name, (F x.name).toArray)) ++ P).lookup b = some (F b).toArray
  | [], h => by simp at h
  | x :: l, h => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases hx : b = x.name
    · subst hx; simp
    · have : (b == x.name) = false := by simpa using hx
      rw [this]
      exact lookup_map_own F P l (by simpa [hx] using h)

theorem lookup_Eg (F : String → List ℕ) (P : Store) {b : String} (hb : b ∈ ownNames C) :
    (Eg C F ++ P).lookup b = some (F b).toArray :=
  lookup_map_own F P _ hb

private theorem put_prefixed_fresh {b : String} (hb : Fresh ap b) (s : Store) (a : Array ℕ) :
    (s.prefixed ap).put b a = s.prefixed ap := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ ap ++ e.1 = b := hb.append_ne e.1
    simp only [Store.prefixed, Store.put, List.map_cons, hx, ite_false, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

theorem put_Eg (F : String → List ℕ) (s : Store) {b : String} (hb : Fresh ap b) (a : Array ℕ) :
    (Eg C F ++ s.prefixed ap).put b a = Eg C (Function.update F b a.toList) ++ s.prefixed ap := by
  have e : (Eg C F ++ s.prefixed ap).put b a = (Eg C F).put b a ++ (s.prefixed ap).put b a := by
    simp [Store.put]
  rw [e, put_prefixed_fresh hb]
  congr 1
  simp only [Eg, Store.put, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Function.update_apply]
  split
  · rename_i h; simp [h]
  · rfl

/-! ### Reading and writing own buffers -/

section RW

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]

theorem get_Eg (F : String → List ℕ) (P : Store) {b : String} (hb : b ∈ ownNames C) :
    (Store.get (Eg C F ++ P) b : m (Array ℕ)) = pure (F b).toArray := by
  simp [Store.get, lookup_Eg C F P hb]

theorem readRef_Eg (κ : ℕ) (F : String → List ℕ) (P : Store) (env : String → ℕ) (r : Ref) (c : ℕ)
    (hb : r.buf ∈ ownNames C) (h : r.idx.eval κ env + c ≤ (F r.buf).length) :
    (readRef κ (Eg C F ++ P) env r c : m (List ℕ)) =
      pure (((F r.buf).drop (r.idx.eval κ env)).take c) := by
  unfold readRef
  rw [get_Eg C F P hb]
  simp only [pure_bind, guardM, List.size_toArray, h, decide_true, ite_true, LawfulFailure.pure_eq]
  rw [read_array _ _ _ (by simpa using h)]

theorem writeRef_Eg (impl : Implementation) (κ : ℕ) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (r : Ref) (ys : List ℕ) (bf : Buffer) (hb : r.buf ∈ ownNames C)
    (hbuf : impl.buffer? r.buf = some bf)
    (hbd : r.idx.eval κ env + ys.length ≤ (F r.buf).length)
    (hw : ∀ y ∈ ys, y < 2 ^ bf.width.eval κ env) :
    (writeRef impl κ (Eg C F ++ s.prefixed ap) env r ys : m Store) =
      pure (Eg C (Function.update F r.buf ((F r.buf).take (r.idx.eval κ env) ++ ys ++
        (F r.buf).drop (r.idx.eval κ env + ys.length))) ++ s.prefixed ap) := by
  unfold writeRef
  rw [get_Eg C F _ hb]
  have hw' : (ys.all fun x => decide (x < 2 ^ bf.width.eval κ env)) = true := by
    simpa using hw
  simp only [pure_bind, hbuf, guardM, List.size_toArray, hbd, decide_true, ite_true, hw',
    LawfulFailure.pure_eq]
  rw [write_array _ _ _ (by simpa using hbd), put_Eg C F s (fresh_ownNames C hb)]

end RW

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph Cslib

variable (C : Consts)

/-- The width of the own buffer `b`. -/
def ownW (b : String) : ℕ :=
  (((ownBuffers C C.κ).find? (·.name == b)).map fun x => x.width.eval 0 fun _ => 0).getD 0

theorem own_width_const : ∀ x ∈ ownBuffers C C.κ, ∃ w, x.width = .const w := by
  intro b hb
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem buffer?_rgraph_own (A : Implementation) (kA : ℕ) (a : Algorithm) {b : String}
    (hb : b ∈ ownNames C) : ∃ bf, (rgraph C A kA a).buffer? b = some bf ∧
      ∀ κ env, bf.width.eval κ env = ownW C b := by
  have hs : ((ownBuffers C C.κ).find? (·.name == b)).isSome := by
    rw [List.find?_isSome]
    simp only [ownNames, List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨x, hx, by simp⟩
  obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨bf, ?_, fun κ env => ?_⟩
  · simp only [Implementation.buffer?, rgraph, List.find?_append, hbf, Option.some_or]
  · obtain ⟨w, hw⟩ := own_width_const C bf (List.mem_of_find?_eq_some hbf)
    simp [ownW, hbf, hw, Size.eval]

theorem writeRef_rg {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (A : Implementation) (kA : ℕ) (a : Algorithm) (κ : ℕ) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (r : Ref) (ys : List ℕ) (hb : r.buf ∈ ownNames C)
    (hbd : r.idx.eval κ env + ys.length ≤ (F r.buf).length)
    (hw : ∀ y ∈ ys, y < 2 ^ ownW C r.buf) :
    (writeRef (rgraph C A kA a) κ (Eg C F ++ s.prefixed ap) env r ys : m Store) =
      pure (Eg C (Function.update F r.buf ((F r.buf).take (r.idx.eval κ env) ++ ys ++
        (F r.buf).drop (r.idx.eval κ env + ys.length))) ++ s.prefixed ap) := by
  obtain ⟨bf, h1, h2⟩ := buffer?_rgraph_own C A kA a hb
  exact writeRef_Eg C _ κ F s env r ys bf hb h1 hbd (by rw [h2]; exact hw)

theorem HB_coins_zero : (HB.coins 0 : NB (List Bool)) = pure [] := by
  apply OptionT.ext
  simp [HB, coins_zero, ProbComp.eval_pure, OptionT.lift]

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph Cslib

/-! ### The monad `NB` -/

theorem tail_of_length_one {l : List ℕ} (h : l.length = 1) : l.tail = [] := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

private noncomputable def both {α β γ : Type} (f : α → β → NB γ) : Option α → Option β → PMF (Option γ)
  | some a, some b => (f a b).run
  | _, _ => PMF.pure none

private theorem nb_bind_bind {α β γ : Type} (x : NB α) (y : NB β) (f : α → β → NB γ) :
    (x >>= fun a => y >>= fun b => f a b).run =
      x.run.bind fun oa => y.run.bind fun ob => both f oa ob := by
  rw [runB_bind]
  congr 1; funext oa
  cases oa with
  | none => simp [both, PMF.bind_const]
  | some a =>
    simp only [runB_bind]
    congr 1; funext ob
    cases ob <;> rfl

/-- Computations of `NB` commute. -/
theorem nb_bind_comm {α β γ : Type} (x : NB α) (y : NB β) (f : α → β → NB γ) :
    (x >>= fun a => y >>= fun b => f a b) = (y >>= fun b => x >>= fun a => f a b) := by
  apply OptionT.ext
  rw [nb_bind_bind, nb_bind_bind, PMF.bind_comm]
  congr 1; funext ob; congr 1; funext oa
  cases oa <;> cases ob <;> rfl

@[simp] theorem guardM_true' {m : Type → Type} [Monad m] [Alternative m] :
    (guardM true : m Unit) = pure () := rfl

@[simp] theorem guardM_false' {m : Type → Type} [Monad m] [Alternative m] :
    (guardM false : m Unit) = failure := rfl

theorem nb_guard_and (a b : Bool) :
    (guardM (a && b) : NB Unit) = guardM a >>= fun _ => guardM b := by
  cases a <;> cases b <;> simp [guardM]

/-- A loop whose rounds each succeed deterministically, with an invariant. -/
theorem foldlM_inv {σ : Type} (f : σ → ℕ → NB σ) (Inv : ℕ → σ → Prop) (s₀ : σ) (h₀ : Inv 0 s₀)
    (n : ℕ) (h : ∀ k < n, ∀ s, Inv k s → ∃ s', f s k = pure s' ∧ Inv (k + 1) s') :
    ∃ s', (List.range n).foldlM f s₀ = pure s' ∧ Inv n s' := by
  induction n with
  | zero => exact ⟨s₀, rfl, h₀⟩
  | succ n ih =>
    obtain ⟨s, hs, hi⟩ := ih fun k hk => h k (by omega)
    obtain ⟨s', hs', hi'⟩ := h n (by omega) s hi
    refine ⟨s', ?_, hi'⟩
    rw [List.range_succ, List.foldlM_append, hs, pure_bind]
    simp [hs']

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph Cslib
open RegevPKE (Public rows dim width matrixBits)

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-! ### The adversary's regions -/

theorem hosts_rg : HostsBuffers (rgraph C A kA a) A ap := by
  intro b
  have h1 : (ownBuffers C C.κ).find? (fun x => x.name == ap ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (fresh_own C x hx).ne_append b
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun x => x.name == ap ++ b) =
      (A.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, rgraph, List.find?_append, h1, h2, Option.none_or]

private theorem put_fresh' {sW : Store} (hW : ∀ e ∈ sW, Fresh ap e.1) (b : String)
    (x : Array ℕ) : sW.put (ap ++ b) x = sW := by
  induction sW with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ e.1 = ap ++ b := (hW _ List.mem_cons_self).ne_append b
    simp only [Store.put, List.map_cons, hx, ite_false, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih fun e he => hW e (List.mem_cons_of_mem _ he)⟩

theorem put_Eg_prefixed (F : String → List ℕ) (s : Store) (b : String) (x : Array ℕ) :
    (Eg C F ++ s.prefixed ap).put (ap ++ b) x = Eg C F ++ (s.put b x).prefixed ap := by
  have : (Eg C F ++ s.prefixed ap).put (ap ++ b) x =
      (Eg C F).put (ap ++ b) x ++ (s.prefixed ap).put (ap ++ b) x := by
    simp [Store.put]
  rw [this, put_fresh' (fresh_Eg C F), Store.prefixed_put]

/-- Writing a region of the adversary. -/
theorem writeRef_pre {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (κ : ℕ) (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (ys : List ℕ) :
    (writeRef (rgraph C A kA a) κ (Eg C F ++ s.prefixed ap) env (r.prefixed ap) ys : m Store) =
      writeRef A κ s env r ys >>= fun s' => pure (Eg C F ++ s'.prefixed ap) := by
  simp only [writeRef, Ref.prefixed, get_prefixed' (fresh_Eg C F), hosts_rg C A kA a r.buf,
    bind_assoc]
  congr 1; funext x
  cases A.buffer? r.buf with
  | none => simp [-bind_pure_comp]
  | some b =>
    simp only [Option.map_some, Buffer.prefixed, bind_assoc, LawfulFailure.pure_eq, pure_bind,
      put_Eg_prefixed]
    rfl

theorem readRef_pre {m : Type → Type} [Monad m] [Alternative m] (κ : ℕ) (F : String → List ℕ)
    (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (Eg C F ++ s.prefixed ap) env (r.prefixed ap) c : m (List ℕ)) =
      readRef κ s env r c :=
  readRef_prefixed' (fresh_Eg C F) κ s env r c

theorem eval_wexp (κ : ℕ) (env : String → ℕ) (r : Ref) :
    (wexp A r.buf).eval κ env = widthAt A κ env r := by
  simp only [wexp, widthAt]
  cases A.buffer? r.buf <;> rfl

/-- The elements read have the count asked for. -/
theorem readRef_bind_congr {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
    [LawfulFailure m] {β : Type} (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ)
    {f g : List ℕ → m β} (h : ∀ v, v.length = c → f v = g v) :
    (readRef κ s env r c >>= f) = readRef κ s env r c >>= g := by
  unfold readRef
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  congr 1; funext x; congr 1; funext u
  exact h _ (by simp)

/-! ### The encoding `E` -/

/-- The declared length of the own buffer `b`. -/
def ownL (b : String) : ℕ :=
  (((ownBuffers C C.κ).find? (·.name == b)).map fun x => x.length.eval 0 fun _ => 0).getD 0

/-- The contents of the own buffers in `E`. -/
def fE (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) (st : SimState)
    (b : String) : List ℕ :=
  match ownVal C p ρ il st b with
  | some v => v
  | none => List.replicate (ownL C b) 0

theorem find_own : ∀ x ∈ ownBuffers C C.κ, (ownBuffers C C.κ).find? (·.name == x.name) = some x := by
  intro b hb
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ownBuffers, scratch, cbuf, List.find?]

theorem E_eq (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) : E C p ρ il st = Eg C (fE C p ρ il st) := by
  simp only [E, Eg]
  apply List.map_congr_left
  intro b hb
  simp only [fE]
  cases ownVal C p ρ il st b.name with
  | some v => rfl
  | none =>
    simp only [ownL, find_own C b hb, Option.map_some, Option.getD_some]
    rfl

theorem Eg_congr {F G : String → List ℕ} (h : ∀ b ∈ ownNames C, F b = G b) : Eg C F = Eg C G := by
  simp only [Eg]
  apply List.map_congr_left
  intro b hb
  rw [h b.name (List.mem_map_of_mem hb)]

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

/-! ### Bits -/

@[simp] theorem forall_le_one_bitsToNats (bs : List Bool) : (∀ x ∈ bitsToNats bs, x ≤ 1) = True :=
  eq_true fun x hx => by have := lt_of_mem_bitsToNats hx; omega

@[simp] theorem forall_le_one_fit_bitsToNats (n : ℕ) (bs : List Bool) :
    (∀ x ∈ fit n (bitsToNats bs), x ≤ 1) = True :=
  eq_true fun x hx => by
    have := all_fit (by norm_num) (fun _ h => lt_of_mem_bitsToNats h) x hx; omega

theorem forall_le_one_of_lt_two {l : List ℕ} (h : ∀ x ∈ l, x < 2) : ∀ x ∈ l, x ≤ 1 :=
  fun x hx => by have := h x hx; omega

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

theorem forall_take {l : List ℕ} {p : ℕ → Prop} (h : ∀ x ∈ l, p x) (n : ℕ) :
    (∀ x ∈ l.take n, p x) = True :=
  eq_true fun x hx => h x (List.mem_of_mem_take hx)

theorem forall_drop {l : List ℕ} {p : ℕ → Prop} (h : ∀ x ∈ l, p x) (n : ℕ) :
    (∀ x ∈ l.drop n, p x) = True :=
  eq_true fun x hx => h x (List.mem_of_mem_drop hx)

theorem all_true_of {l : List ℕ} {f : ℕ → Bool} (h : ∀ x ∈ l, f x = true) : l.all f = true :=
  List.all_eq_true.mpr h

end SigabaNeo.Examples.Regev.Red.OracleProof

namespace SigabaNeo.Examples.Regev.Red.OracleProof

theorem ite_fit (c : Prop) [Decidable c] (n : ℕ) (x y : List ℕ) :
    (if c then fit n x else fit n y) = fit n (if c then x else y) := by
  split <;> rfl

theorem forall_mem_ite (c : Prop) [Decidable c] (x y : List ℕ) (p : ℕ → Prop) :
    (∀ z ∈ (if c then x else y), p z) = ((c → ∀ z ∈ x, p z) ∧ (¬ c → ∀ z ∈ y, p z)) := by
  split <;> simp_all

theorem forall_fit_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) (n : ℕ) :
    (∀ x ∈ fit n l, x ≤ b) = True :=
  eq_true fun x hx => by
    simp only [fit] at hx
    rcases List.mem_append.mp (List.mem_of_mem_take hx) with h' | h'
    · exact h x h'
    · rw [List.eq_of_mem_replicate h']; exact Nat.zero_le _

theorem forall_fit_lt {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x < b) (hb : 0 < b) (n : ℕ) :
    (∀ x ∈ fit n l, x < b) = True :=
  eq_true (all_fit hb h)

end SigabaNeo.Examples.Regev.Red.OracleProof
