import SigabaNeoStd.Circuit.Run.Sizes
import SigabaNeoStd.Circuit.OutputShape
import SigabaNeoStd.Circuit.Run.Call

/-!
# Runs that cannot fail

A run of a circuit fails when a reference is out of bounds, an element does not fit its buffer, or
a Component's output has the wrong shape. `Safe n env` collects these conditions for every node of `n`
(calls, sequences, loops, copies and selections), evaluated in the environment of the node; they
mention only sizes, never the values in the buffers. `safe_run`: a safe node, run on a store whose
buffers have their lengths and fit their widths (`Fits`), never fails, keeps `Fits` and changes
only the buffers it writes (`writes`).

"Never fails" is `Good NF Q x`: `x` is the image of a computation built from `pure`, `bind` and
the coins of the handler (a predicate `NF` closed under these), whose results satisfy `Q`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit

/-! ### Computations without failure -/

section Good

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A class of computations closed under `pure` and `bind` (for example those that never fail). -/
structure NoFail (m : Type → Type) [Monad m] where
  P : ∀ {α : Type}, m α → Prop
  pure' : ∀ {α : Type} (a : α), P (pure a)
  bind' : ∀ {α β : Type} (x : m α) (f : α → m β), P x → (∀ a, P (f a)) → P (x >>= f)

/-- `x` is a computation of the class `NF` whose results satisfy `Q`. -/
def Good (NF : NoFail m) {α : Type} (Q : α → Prop) (x : m α) : Prop :=
  ∃ y : m {a // Q a}, NF.P y ∧ x = Subtype.val <$> y

variable (NF : NoFail m)

theorem good_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Good NF Q (pure a) :=
  ⟨pure ⟨a, h⟩, NF.pure' _, by simp⟩

theorem good_bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : m α} {f : α → m β}
    (hx : Good NF Q x) (hf : ∀ a, Q a → Good NF R (f a)) : Good NF R (x >>= f) := by
  obtain ⟨y, hy, rfl⟩ := hx
  choose g hg using fun a : {a // Q a} => hf a.1 a.2
  refine ⟨y >>= fun a => Classical.choose (hf a.1 a.2), NF.bind' _ _ hy fun a =>
    (Classical.choose_spec (hf a.1 a.2)).1, ?_⟩
  simp only [map_bind, bind_map_left]
  congr 1
  funext a
  exact (Classical.choose_spec (hf a.1 a.2)).2

theorem good_mono {α : Type} {Q R : α → Prop} {x : m α} (h : ∀ a, Q a → R a) (hx : Good NF Q x) :
    Good NF R x := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(fun a => ⟨a.1, h a.1 a.2⟩) <$> y, ?_, by simp [Functor.map_map]⟩
  rw [map_eq_bind_pure_comp]
  exact NF.bind' _ _ hy fun _ => NF.pure' _

theorem good_of_P {α : Type} {x : m α} (hx : NF.P x) : Good NF (fun _ => True) x := by
  refine ⟨(fun a => ⟨a, trivial⟩) <$> x, ?_, by simp [Functor.map_map]⟩
  rw [map_eq_bind_pure_comp]
  exact NF.bind' _ _ hx fun _ => NF.pure' _

theorem good_foldlM {α β : Type} {Q : α → Prop} (f : α → β → m α) :
    ∀ (l : List β) (a : α), (∀ a b, b ∈ l → Q a → Good NF Q (f a b)) → Q a →
      Good NF Q (l.foldlM f a)
  | [], a, _, ha => by simpa using good_pure NF ha
  | b :: l, a, hf, ha => by
    rw [List.foldlM_cons]
    exact good_bind NF (hf a b (.head _) ha) fun a' ha' =>
      good_foldlM f l a' (fun a b hb => hf a b (.tail _ hb)) ha'

/-- `good_foldlM` over `List.range n` with an invariant depending on the index. -/
theorem good_range {α : Type} (Q : ℕ → α → Prop) (f : α → ℕ → m α) :
    ∀ (n : ℕ) (a : α), Q 0 a → (∀ k < n, ∀ a, Q k a → Good NF (Q (k + 1)) (f a k)) →
      Good NF (Q n) ((List.range n).foldlM f a)
  | 0, a, ha, _ => by simpa using good_pure NF ha
  | n + 1, a, ha, hf => by
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (good_range Q f n a ha fun k hk => hf k (by omega)) fun a' ha' => ?_
    simpa using hf n (by omega) a' ha'

end Good

/-! ### Stores that fit the buffers -/

section Fits

variable (impl : Implementation) (κ : ℕ)

/-- Every buffer of the circuit is in the store, with its length and elements fitting its width. -/
def Fits (env : String → ℕ) (s : Store) : Prop :=
  ∀ nm b, impl.buffer? nm = some b → ∃ a, s.lookup nm = some a ∧
    a.size = b.length.eval κ env ∧ ∀ x ∈ a.toList, x < 2 ^ b.width.eval κ env

/-- No buffer length or width mentions `i`. -/
def NoBufVar (i : String) : Prop :=
  ∀ b ∈ impl.buffers, i ∉ b.length.vars ∧ i ∉ b.width.vars

theorem mem_of_buffer? {nm : String} {b : Buffer} (h : impl.buffer? nm = some b) :
    b ∈ impl.buffers :=
  List.mem_of_find?_eq_some h

theorem fits_bindVar {env : String → ℕ} {i : String} (k : ℕ) (hi : NoBufVar impl i) (s : Store) :
    Fits impl κ (bindVar env i k) s ↔ Fits impl κ env s := by
  have key : ∀ (e : Size), i ∉ e.vars → e.eval κ (bindVar env i k) = e.eval κ env := fun e he =>
    eval_congr κ e _ _ fun z hz => by
      have : z ≠ i := fun h => he (h ▸ hz)
      simp [bindVar, this]
  constructor
  · intro h nm b hb
    obtain ⟨a, ha, hs, hw⟩ := h nm b hb
    have hv := hi b (mem_of_buffer? impl hb)
    exact ⟨a, ha, by rw [hs, key _ hv.1], by rw [← key _ hv.2]; exact hw⟩
  · intro h nm b hb
    obtain ⟨a, ha, hs, hw⟩ := h nm b hb
    have hv := hi b (mem_of_buffer? impl hb)
    exact ⟨a, ha, by rw [hs, key _ hv.1], by rw [key _ hv.2]; exact hw⟩

theorem fits_put {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) {r : String} {b : Buffer}
    {a : Array ℕ} (hb : impl.buffer? r = some b) (ha : s.lookup r = some a) {i : ℕ} {ys : List ℕ}
    (hi : i + ys.length ≤ a.size) (hy : ∀ y ∈ ys, y < 2 ^ b.width.eval κ env) :
    Fits impl κ env (s.put r (wr a i ys)) := by
  intro nm b' hb'
  by_cases h : nm = r
  · subst h
    rw [hb] at hb'
    cases hb'
    obtain ⟨a', ha', hs', hw'⟩ := hs nm b hb
    rw [ha] at ha'
    cases ha'
    refine ⟨wr a i ys, lookup_put_self' s nm _ (by rw [ha]; rfl), by rw [size_wr _ _ _ hi, hs'],
      all_lt_wr hw' hy⟩
  · rw [lookup_put_ne' s r nm _ h]
    exact hs nm b' hb'

end Fits

/-! ### Safe nodes -/

section Safe

variable (impl : Implementation) (κ : ℕ)

/-- `P` holds of the buffer, if there is one. -/
def BufOK (P : Buffer → Prop) : Option Buffer → Prop
  | some b => P b
  | none => False

@[simp] theorem bufOK_some (P : Buffer → Prop) (b : Buffer) : BufOK P (some b) = P b := rfl

theorem bufOK_iff (P : Buffer → Prop) (o : Option Buffer) : BufOK P o ↔ ∃ b, o = some b ∧ P b := by
  cases o <;> simp [BufOK]

/-- An input port read at a reference: in bounds, the buffer's elements fit the port. -/
def InOK (env : String → ℕ) (E : String → ℕ) (q : Port × Ref) : Prop :=
  BufOK (fun b => q.2.idx.eval κ env + q.1.count.eval 0 E ≤ b.length.eval κ env ∧
    b.width.eval κ env ≤ q.1.width.eval 0 E) (impl.buffer? q.2.buf)

/-- An output port written at a reference: in bounds, the port's elements fit the buffer. -/
def OutOK (env : String → ℕ) (E : String → ℕ) (q : Port × Ref) : Prop :=
  BufOK (fun b => q.2.idx.eval κ env + q.1.count.eval 0 E ≤ b.length.eval κ env ∧
    q.1.width.eval 0 E ≤ b.width.eval κ env) (impl.buffer? q.2.buf)

/-- References to `c` elements of buffers, in bounds, the source fitting the destination. -/
def MoveOK (env : String → ℕ) (src d : Ref) (c : ℕ) : Prop :=
  BufOK (fun b1 => BufOK (fun b2 => src.idx.eval κ env + c ≤ b1.length.eval κ env ∧
    d.idx.eval κ env + c ≤ b2.length.eval κ env ∧ b1.width.eval κ env ≤ b2.width.eval κ env)
    (impl.buffer? d.buf)) (impl.buffer? src.buf)

/-- A reference to one element, in bounds. -/
def OneOK (env : String → ℕ) (r : Ref) : Prop :=
  BufOK (fun b => r.idx.eval κ env + 1 ≤ b.length.eval κ env) (impl.buffer? r.buf)

mutual
/-- The conditions under which a node cannot fail, in the environment of the node. -/
def Safe : Node → (String → ℕ) → Prop
  | .call op ps ins outs, env =>
    ins.length = op.component.inputs.length ∧ outs.length = op.component.outputs.length ∧
    (∀ q ∈ op.component.inputs.zip ins, InOK impl κ env (op.component.env (ps.map (·.eval κ env))) q) ∧
    (∀ xs, op.component.require (ps.map (·.eval κ env)) xs = true) ∧
    OutShape op.component (ps.map (·.eval κ env)) ∧
    (∀ q ∈ op.component.outputs.zip outs, OutOK impl κ env (op.component.env (ps.map (·.eval κ env))) q)
  | .seq ns, env => SafeAll ns env
  | .loop i n b, env => NoBufVar impl i ∧ ∀ k < n.eval κ env, Safe b (bindVar env i k)
  | .copy d src c, env => MoveOK impl κ env src d (c.eval κ env)
  | .select d c a b, env => OneOK impl κ env c ∧ MoveOK impl κ env a d 1 ∧ MoveOK impl κ env b d 1
  | _, _ => False

def SafeAll : List Node → (String → ℕ) → Prop
  | [], _ => True
  | n :: ns, env => Safe n env ∧ SafeAll ns env
end

mutual
/-- The buffers a node may write. -/
def writes : Node → List String
  | .call _ _ _ outs => outs.map (·.buf)
  | .seq ns => writesAll ns
  | .loop _ _ b => writes b
  | .copy d _ _ => [d.buf]
  | .select d _ _ _ => [d.buf]
  | _ => []

def writesAll : List Node → List String
  | [] => []
  | n :: ns => writes n ++ writesAll ns
end

end Safe

/-! ### Safe nodes do not fail -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

theorem mapM_eq_pure {α β : Type} (f : α → m β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, f a = pure (g a)) → l.mapM f = pure (l.map g)
  | [], _ => by simp
  | a :: l, h => by
    rw [List.mapM_cons, h a (.head _), mapM_eq_pure f g l fun b hb => h b (.tail _ hb)]
    simp

/-- The array of a reference that fits. -/
theorem readRef_fits {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) {b : Buffer}
    {r : Ref} {c : ℕ} (hb : impl.buffer? r.buf = some b) (hi : r.idx.eval κ env + c ≤ b.length.eval κ env) :
    ∃ a, s.lookup r.buf = some a ∧ a.size = b.length.eval κ env ∧
      (∀ x ∈ a.toList, x < 2 ^ b.width.eval κ env) ∧
      (readRef κ s env r c : m (List ℕ)) = pure ((a.toList.drop (r.idx.eval κ env)).take c) := by
  obtain ⟨a, ha, hsz, hw⟩ := hs r.buf b hb
  exact ⟨a, ha, hsz, hw, readRef_eq κ ha (by omega)⟩

theorem reads_ok {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) (E : String → ℕ) :
    ∀ (ports : List Port) (refs : List Ref), refs.length = ports.length →
      (∀ q ∈ ports.zip refs, InOK impl κ env E q) →
      ∃ xs : List (List ℕ), ((ports.zip refs).mapM fun q =>
          (readRef κ s env q.2 (q.1.count.eval 0 E) : m (List ℕ))) = pure xs ∧
        ((ports.zip xs).all fun q => q.2.all (· < 2 ^ q.1.width.eval 0 E)) = true ∧
        xs.length = ports.length ∧
        xs = (ports.zip refs).map fun q => rdRef κ s env q.2 (q.1.count.eval 0 E)
  | [], [], _, _ => ⟨[], by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | p :: ports, r :: refs, hl, hq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨b, hb, hi, hw⟩ := (bufOK_iff _ _).mp (hq (p, r) (.head _))
    obtain ⟨a, ha, -, haw, hrd⟩ := readRef_fits impl κ hs (m := m) hb hi
    obtain ⟨xs, hxs, hall, hlen, hxv⟩ := reads_ok hs E ports refs hl fun q hq' => hq q (.tail _ hq')
    refine ⟨((a.toList.drop (r.idx.eval κ env)).take (p.count.eval 0 E)) :: xs, ?_, ?_, by simp [hlen],
      by simp [hxv, rdRef, ha]⟩
    · simp only [List.zip_cons_cons, List.mapM_cons, hrd, hxs, pure_bind, LawfulFailure.pure_eq]
    · simp only [List.zip_cons_cons, List.all_cons, hall, Bool.and_true, List.all_eq_true,
        decide_eq_true_eq]
      intro x hx
      exact lt_of_lt_of_le (haw x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (Nat.pow_le_pow_right (by norm_num) hw)

theorem writes_ok {env : String → ℕ} (E : String → ℕ) :
    ∀ (ports : List Port) (refs : List Ref) (ys : List (List ℕ)) (s : Store), Fits impl κ env s →
      refs.length = ports.length → ys.length = ports.length →
      (∀ q ∈ ports.zip refs, OutOK impl κ env E q) →
      (∀ q ∈ ports.zip ys, q.2.length = q.1.count.eval 0 E ∧ ∀ y ∈ q.2, y < 2 ^ q.1.width.eval 0 E) →
      ∃ s', ((refs.zip ys).foldlM (fun s q => writeRef impl κ s env q.1 q.2) s : m Store) = pure s' ∧
        Fits impl κ env s' ∧ ∀ c, c ∉ refs.map (·.buf) → s'.lookup c = s.lookup c
  | [], [], [], s, hs, _, _, _, _ => ⟨s, by simp, hs, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp at h
  | p :: ports, r :: refs, y :: ys, s, hs, hl, hly, hq, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hly
    obtain ⟨b, hb, hi, hw⟩ := (bufOK_iff _ _).mp (hq (p, r) (.head _))
    obtain ⟨hyl, hyw⟩ := hy (p, y) (.head _)
    obtain ⟨a, ha, hsz, -⟩ := hs r.buf b hb
    have hi' : r.idx.eval κ env + y.length ≤ a.size := by rw [hyl, hsz]; exact hi
    have hyw' : ∀ x ∈ y, x < 2 ^ b.width.eval κ env := fun x hx =>
      lt_of_lt_of_le (hyw x hx) (Nat.pow_le_pow_right (by norm_num) hw)
    have hs1 := fits_put impl κ hs hb ha hi' hyw'
    obtain ⟨s', hs', hfit, hkeep⟩ := writes_ok E ports refs ys _ hs1 hl hly
      (fun q hq' => hq q (.tail _ hq')) (fun q hq' => hy q (.tail _ hq'))
    refine ⟨s', ?_, hfit, fun c hc => ?_⟩
    · simp only [List.zip_cons_cons, List.foldlM_cons]
      rw [writeRef_eq impl κ ha hb hi' hyw', LawfulFailure.pure_eq, pure_bind, hs']
    · simp only [List.map_cons, List.mem_cons, not_or] at hc
      rw [hkeep c hc.2, lookup_put_ne' _ _ _ _ hc.1]

variable (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
include hc

theorem good_call {op : Op} {ps : List Size} {ins outs : List Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.call op ps ins outs) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ ∀ c, c ∉ outs.map (·.buf) → s'.lookup c = s.lookup c)
      (Node.run impl κ H (.call op ps ins outs) env s) := by
  obtain ⟨hli, hlo, hin, hreq, hshape, hout⟩ := hsafe
  obtain ⟨xs, hxs, hall, hlen, -⟩ := reads_ok impl κ (m := m) hs _ op.component.inputs ins hli hin
  rw [Node.run]
  simp only [hli, hlo, and_self, decide_true, guardM, ite_true, LawfulFailure.pure_eq, pure_bind]
  rw [hxs]
  simp only [LawfulFailure.pure_eq, pure_bind, hall, hreq, ite_true]
  refine good_bind NF (good_of_P NF (hc _)) fun cs _ => ?_
  obtain ⟨hyl, hyw⟩ := hshape xs cs
  obtain ⟨s', hs', hfit, hkeep⟩ := writes_ok impl κ (m := m) (env := env) _ op.component.outputs outs
    (op.component.meaning (ps.map (·.eval κ env)) xs cs) s hs hlo hyl hout hyw
  simp only [hyl, decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, hs']
  exact good_pure NF ⟨hfit, hkeep⟩

theorem good_copy {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ ∀ x, x ∉ [d.buf] → s'.lookup x = s.lookup x)
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨a1, -, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hb1 hi1
  obtain ⟨a2, ha2, hsz2, -⟩ := hs d.buf b2 hb2
  rw [Node.run_copy, hrd, LawfulFailure.pure_eq, pure_bind]
  have hl : d.idx.eval κ env + ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length ≤
      a2.size := by
    rw [hsz2]; exact le_trans (by simp) hi2
  have hw' : ∀ y ∈ (a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b2.width.eval κ env := fun y hy =>
    lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  rw [writeRef_eq impl κ ha2 hb2 hl hw', LawfulFailure.pure_eq]
  refine good_pure NF ⟨fits_put impl κ hs hb2 ha2 hl hw', fun x hx => ?_⟩
  simp only [List.mem_singleton] at hx
  exact lookup_put_ne' _ _ _ _ hx

theorem good_select {d c a b : Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.select d c a b) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ ∀ x, x ∉ [d.buf] → s'.lookup x = s.lookup x)
      (Node.run impl κ H (.select d c a b) env s) := by
  obtain ⟨hc1, ha1, hb1⟩ := hsafe
  obtain ⟨bc, hbc, hic⟩ := (bufOK_iff _ _).mp hc1
  obtain ⟨ba, hba, ha2⟩ := (bufOK_iff _ _).mp ha1
  obtain ⟨bd, hbd, hia, hid, hwa⟩ := (bufOK_iff _ _).mp ha2
  obtain ⟨bb, hbb, hb2⟩ := (bufOK_iff _ _).mp hb1
  obtain ⟨bd', hbd', hib, -, hwb⟩ := (bufOK_iff _ _).mp hb2
  rw [hbd] at hbd'
  cases hbd'
  obtain ⟨ac, -, -, -, hrc⟩ := readRef_fits impl κ (m := m) hs hbc hic
  rw [Node.run]
  simp only [hrc, LawfulFailure.pure_eq, pure_bind]
  obtain ⟨ad, had, hszd, -⟩ := hs d.buf bd hbd
  have key : ∀ (r : Ref) (br : Buffer), impl.buffer? r.buf = some br →
      r.idx.eval κ env + 1 ≤ br.length.eval κ env → br.width.eval κ env ≤ bd.width.eval κ env →
      Good NF (fun s' => Fits impl κ env s' ∧ ∀ x, x ∉ [d.buf] → s'.lookup x = s.lookup x)
        (readRef κ s env r 1 >>= fun ys => writeRef impl κ s env d ys) := by
    intro r br hbr hir hwr
    obtain ⟨ar, -, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hbr hir
    rw [hrd, LawfulFailure.pure_eq, pure_bind]
    have hl : d.idx.eval κ env + ((ar.toList.drop (r.idx.eval κ env)).take 1).length ≤ ad.size := by
      rw [hszd]; exact le_trans (by simp) hid
    have hw' : ∀ y ∈ (ar.toList.drop (r.idx.eval κ env)).take 1, y < 2 ^ bd.width.eval κ env :=
      fun y hy => lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
        (Nat.pow_le_pow_right (by norm_num) hwr)
    rw [writeRef_eq impl κ had hbd hl hw', LawfulFailure.pure_eq]
    refine good_pure NF ⟨fits_put impl κ hs hbd had hl hw', fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    exact lookup_put_ne' _ _ _ _ hx
  split
  · exact key a ba hba hia hwa
  · exact key b bb hbb hib hwb

mutual
/-- **A safe node does not fail**, keeps the store fitting and changes only what it writes. -/
theorem safe_run : ∀ (n : Node) (env : String → ℕ) (s : Store), Safe impl κ n env →
    Fits impl κ env s →
    Good NF (fun s' => Fits impl κ env s' ∧ ∀ c, c ∉ writes n → s'.lookup c = s.lookup c)
      (Node.run impl κ H n env s)
  | .call op ps ins outs, env, s, h, hs => by
    simpa [writes] using good_call impl κ H NF hc h hs
  | .seq ns, env, s, h, hs => by
    rw [Node.run_seq]
    simpa [writes] using safe_runAll ns env s h hs
  | .loop i n b, env, s, h, hs => by
    obtain ⟨hi, hb⟩ := h
    rw [Node.run_loop]
    refine good_foldlM NF _ _ s (fun s' k hk hs' => ?_) ⟨hs, fun _ _ => rfl⟩
    have hk' : k < n.eval κ env := List.mem_range.mp hk
    have h1 := safe_run b (bindVar env i k) s' (hb k hk') ((fits_bindVar impl κ k hi s').mpr hs'.1)
    refine good_mono NF (fun s'' h2 => ⟨(fits_bindVar impl κ k hi s'').mp h2.1, fun c hc => ?_⟩) h1
    rw [h2.2 c (by simpa [writes] using hc), hs'.2 c hc]
  | .copy d src c, env, s, h, hs => by
    simpa [writes] using good_copy impl κ H NF hc h hs
  | .select d c a b, env, s, h, hs => by
    simpa [writes] using good_select impl κ H NF hc h hs
  | .parallel .., _, _, h, _ => by simp [Safe] at h
  | .until .., _, _, h, _ => by simp [Safe] at h
  | .gather .., _, _, h, _ => by simp [Safe] at h
  | .oracle .., _, _, h, _ => by simp [Safe] at h
  | .invoke .., _, _, h, _ => by simp [Safe] at h

theorem safe_runAll : ∀ (ns : List Node) (env : String → ℕ) (s : Store), SafeAll impl κ ns env →
    Fits impl κ env s →
    Good NF (fun s' => Fits impl κ env s' ∧ ∀ c, c ∉ writesAll ns → s'.lookup c = s.lookup c)
      (Node.runAll impl κ H ns env s)
  | [], env, s, _, hs => by
    rw [Node.runAll_nil, LawfulFailure.pure_eq]
    exact good_pure NF ⟨hs, fun _ _ => rfl⟩
  | n :: ns, env, s, h, hs => by
    obtain ⟨hn, hns⟩ := h
    rw [Node.runAll_cons]
    refine good_bind NF (safe_run n env s hn hs) fun s1 h1 => ?_
    refine good_mono NF (fun s2 h2 => ⟨h2.1, fun c hc => ?_⟩) (safe_runAll ns env s1 hns h1.1)
    simp only [writesAll, List.mem_append, not_or] at hc
    rw [h2.2 c hc.2, h1.2 c hc.1]
end

end Run

/-! ### Values of single nodes -/

section Vals

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

theorem writes_vals {env : String → ℕ} (E : String → ℕ) :
    ∀ (ports : List Port) (refs : List Ref) (ys : List (List ℕ)) (s : Store), Fits impl κ env s →
      refs.length = ports.length → ys.length = ports.length →
      (∀ q ∈ ports.zip refs, OutOK impl κ env E q) →
      (∀ q ∈ ports.zip ys, q.2.length = q.1.count.eval 0 E ∧ ∀ y ∈ q.2, y < 2 ^ q.1.width.eval 0 E) →
      (refs.map (·.buf)).Nodup →
      ∃ s', ((refs.zip ys).foldlM (fun s q => writeRef impl κ s env q.1 q.2) s : m Store) = pure s' ∧
        Fits impl κ env s' ∧ (∀ c, c ∉ refs.map (·.buf) → s'.lookup c = s.lookup c) ∧
        ∀ q ∈ refs.zip ys, ∃ a, s.lookup q.1.buf = some a ∧
          s'.lookup q.1.buf = some (wr a (q.1.idx.eval κ env) q.2)
  | [], [], [], s, hs, _, _, _, _, _ => ⟨s, by simp, hs, fun _ _ => rfl, by simp⟩
  | [], _ :: _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _ => by simp at h
  | p :: ports, r :: refs, y :: ys, s, hs, hl, hly, hq, hy, hnd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hly
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨b, hb, hi, hw⟩ := (bufOK_iff _ _).mp (hq (p, r) (.head _))
    obtain ⟨hyl, hyw⟩ := hy (p, y) (.head _)
    obtain ⟨a, ha, hsz, -⟩ := hs r.buf b hb
    have hi' : r.idx.eval κ env + y.length ≤ a.size := by rw [hyl, hsz]; exact hi
    have hyw' : ∀ x ∈ y, x < 2 ^ b.width.eval κ env := fun x hx =>
      lt_of_lt_of_le (hyw x hx) (Nat.pow_le_pow_right (by norm_num) hw)
    have hs1 := fits_put impl κ hs hb ha hi' hyw'
    obtain ⟨s', hs', hfit, hkeep, hval⟩ := writes_vals E ports refs ys _ hs1 hl hly
      (fun q hq' => hq q (.tail _ hq')) (fun q hq' => hy q (.tail _ hq')) hnd.2
    refine ⟨s', ?_, hfit, fun c hc => ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.foldlM_cons]
      rw [writeRef_eq impl κ ha hb hi' hyw', LawfulFailure.pure_eq, pure_bind, hs']
    · simp only [List.map_cons, List.mem_cons, not_or] at hc
      rw [hkeep c hc.2, lookup_put_ne' _ _ _ _ hc.1]
    · intro q hq'
      simp only [List.zip_cons_cons, List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · refine ⟨a, ha, ?_⟩
        rw [hkeep _ hnd.1]
        exact lookup_put_self' s _ _ (by rw [ha]; rfl)
      · obtain ⟨a', ha', hs'a⟩ := hval q hq'
        have hne : q.1.buf ≠ r.buf := by
          intro h
          apply hnd.1
          rw [← h]
          exact List.mem_map_of_mem (List.of_mem_zip hq').1
        rw [lookup_put_ne' _ _ _ _ hne] at ha'
        exact ⟨a', ha', hs'a⟩

variable (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
include hc

/-- **A call, with the values it writes.** The outputs are written to distinct buffers. -/
theorem good_call_vals {op : Op} {ps : List Size} {ins outs : List Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins outs) env) (hs : Fits impl κ env s)
    (hnd : (outs.map (·.buf)).Nodup) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ∉ outs.map (·.buf) → s'.lookup c = s.lookup c) ∧
      ∃ cs, ∀ q ∈ outs.zip (op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs),
        ∃ a, s.lookup q.1.buf = some a ∧ s'.lookup q.1.buf = some (wr a (q.1.idx.eval κ env) q.2))
      (Node.run impl κ H (.call op ps ins outs) env s) := by
  obtain ⟨hli, hlo, hin, hreq, hshape, hout⟩ := hsafe
  obtain ⟨xs, hxs, hall, hlen, hxv⟩ := reads_ok impl κ (m := m) hs _ op.component.inputs ins hli hin
  rw [Node.run]
  simp only [hli, hlo, and_self, decide_true, guardM, ite_true, LawfulFailure.pure_eq, pure_bind]
  rw [hxs]
  simp only [LawfulFailure.pure_eq, pure_bind, hall, hreq, ite_true]
  refine good_bind NF (good_of_P NF (hc _)) fun cs _ => ?_
  obtain ⟨hyl, hyw⟩ := hshape xs cs
  obtain ⟨s', hs', hfit, hkeep, hval⟩ := writes_vals impl κ (m := m) (env := env) _ op.component.outputs
    outs (op.component.meaning (ps.map (·.eval κ env)) xs cs) s hs hlo hyl hout hyw hnd
  simp only [hyl, decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, hs']
  exact good_pure NF ⟨hfit, hkeep, cs, by rw [← hxv]; exact hval⟩

/-- **A selection, with the value it writes.** -/
theorem good_select_val {d c a b : Ref} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.select d c a b) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      ∃ ad, s.lookup d.buf = some ad ∧ s'.lookup d.buf = some (wr ad (d.idx.eval κ env)
        (if (rdRef κ s env c 1).headD 0 ≠ 0 then rdRef κ s env a 1 else rdRef κ s env b 1)))
      (Node.run impl κ H (.select d c a b) env s) := by
  obtain ⟨hc1, ha1, hb1⟩ := hsafe
  obtain ⟨bc, hbc, hic⟩ := (bufOK_iff _ _).mp hc1
  obtain ⟨ba, hba, ha2⟩ := (bufOK_iff _ _).mp ha1
  obtain ⟨bd, hbd, hia, hid, hwa⟩ := (bufOK_iff _ _).mp ha2
  obtain ⟨bb, hbb, hb2⟩ := (bufOK_iff _ _).mp hb1
  obtain ⟨bd', hbd', hib, -, hwb⟩ := (bufOK_iff _ _).mp hb2
  rw [hbd] at hbd'
  cases hbd'
  obtain ⟨ac, hac, -, -, hrc⟩ := readRef_fits impl κ (m := m) hs hbc hic
  rw [Node.run]
  simp only [hrc, LawfulFailure.pure_eq, pure_bind]
  obtain ⟨ad, had, hszd, -⟩ := hs d.buf bd hbd
  have hrdc : rdRef κ s env c 1 = (ac.toList.drop (c.idx.eval κ env)).take 1 := by
    simp [rdRef, hac]
  have key : ∀ (r : Ref) (br : Buffer), impl.buffer? r.buf = some br →
      r.idx.eval κ env + 1 ≤ br.length.eval κ env → br.width.eval κ env ≤ bd.width.eval κ env →
      Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
        ∃ ad', s.lookup d.buf = some ad' ∧ s'.lookup d.buf = some (wr ad' (d.idx.eval κ env)
          (rdRef κ s env r 1)))
        (readRef κ s env r 1 >>= fun ys => writeRef impl κ s env d ys) := by
    intro r br hbr hir hwr
    obtain ⟨ar, har, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hbr hir
    rw [hrd, LawfulFailure.pure_eq, pure_bind]
    have hl : d.idx.eval κ env + ((ar.toList.drop (r.idx.eval κ env)).take 1).length ≤ ad.size := by
      rw [hszd]; exact le_trans (by simp) hid
    have hw' : ∀ y ∈ (ar.toList.drop (r.idx.eval κ env)).take 1, y < 2 ^ bd.width.eval κ env :=
      fun y hy => lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
        (Nat.pow_le_pow_right (by norm_num) hwr)
    rw [writeRef_eq impl κ had hbd hl hw', LawfulFailure.pure_eq]
    refine good_pure NF ⟨fits_put impl κ hs hbd had hl hw', fun x hx => lookup_put_ne' _ _ _ _ hx,
      ad, had, ?_⟩
    rw [lookup_put_self' s _ _ (by rw [had]; rfl)]
    simp [rdRef, har]
  by_cases h : (rdRef κ s env c 1).headD 0 = 0
  · have h2 : ¬ ((ac.toList.drop (c.idx.eval κ env)).take 1).headD 0 ≠ 0 := by
      rw [← hrdc]; exact not_not.mpr h
    have h3 : ¬ (rdRef κ s env c 1).headD 0 ≠ 0 := not_not.mpr h
    rw [if_neg h2, if_neg h3]
    exact key b bb hbb hib hwb
  · have h2 : ((ac.toList.drop (c.idx.eval κ env)).take 1).headD 0 ≠ 0 := by
      rw [← hrdc]; exact h
    rw [if_pos h2, if_pos h]
    exact key a ba hba hia hwa

end Vals

/-- The lookup of a buffer of a fitting store. -/
theorem fits_lookup (impl : Implementation) (κ : ℕ) {env : String → ℕ} {s : Store} (hs : Fits impl κ env s) {nm : String} {b : Buffer}
    (hb : impl.buffer? nm = some b) : ∃ a, s.lookup nm = some a ∧ a.size = b.length.eval κ env := by
  obtain ⟨a, h1, h2, -⟩ := hs nm b hb
  exact ⟨a, h1, h2⟩

theorem safeAll_append {impl : Implementation} {κ : ℕ} {env : String → ℕ} :
    ∀ l₁ l₂ : List Node, SafeAll impl κ (l₁ ++ l₂) env ↔ SafeAll impl κ l₁ env ∧ SafeAll impl κ l₂ env
  | [], l₂ => by simp [SafeAll]
  | n :: l₁, l₂ => by
    simp only [List.cons_append, SafeAll, safeAll_append l₁ l₂, and_assoc]

end SigabaNeo.Circuit.Run
