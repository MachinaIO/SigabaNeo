import SigabaNeoStd.Circuit.Ops.Words
import SigabaNeoStd.Circuit.Run

/-!
# One node at a time

Run lemmas stated through the lookups of a store, so that a run is followed on the few buffers it
touches, not on the whole store:

* `readRef_eq`, `writeRef_eq`: a read and a write in bounds (`wr` is the written array);
* `run_call`: a call whose inputs are read and fit, then its coins, then its writes;
* `run_call1`: a call with one output, written in bounds with elements that fit;
* `lookup_put_self'`, `lookup_put_ne'`: lookups after a write.
-/

set_option linter.overlappingInstances false

namespace SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit
open SigabaNeo.Circuit.Ops (read_array write_array')

/-- The array `a` with `ys` written from `i`. -/
def wr (a : Array ℕ) (i : ℕ) (ys : List ℕ) : Array ℕ :=
  (a.toList.take i ++ ys ++ a.toList.drop (i + ys.length)).toArray

@[simp] theorem size_wr (a : Array ℕ) (i : ℕ) (ys : List ℕ) (h : i + ys.length ≤ a.size) :
    (wr a i ys).size = a.size := by
  simp [wr]; omega

theorem lookup_put_self' (s : Store) (b : String) (a : Array ℕ) (h : (s.lookup b).isSome) :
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

theorem lookup_put_ne' (s : Store) (b c : String) (a : Array ℕ) (h : c ≠ b) :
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

theorem put_put' (s : Store) (b : String) (a a' : Array ℕ) : (s.put b a).put b a' = s.put b a' := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨d, v⟩ := p
    simp only [Store.put, List.map_cons] at ih ⊢
    by_cases hd : d = b <;> simp [hd, ih]

theorem isSome_lookup_put (s : Store) (b c : String) (a : Array ℕ) (h : (s.lookup c).isSome) :
    ((s.put b a).lookup c).isSome := by
  by_cases hc : c = b
  · subst hc; rw [lookup_put_self' s c a h]; rfl
  · rw [lookup_put_ne' s b c a hc]; exact h

/-- Writing a block over a block of the same length. -/
theorem wr_mid (P Z Q ys : List ℕ) (i : ℕ) (hi : i = P.length) (hz : Z.length = ys.length) :
    wr (P ++ Z ++ Q).toArray i ys = (P ++ ys ++ Q).toArray := by
  subst hi
  simp only [wr, List.append_assoc]
  rw [List.take_left' rfl, show P.length + ys.length = (P ++ Z).length by simp [hz],
    show P ++ (Z ++ Q) = (P ++ Z) ++ Q by simp, List.drop_left' rfl]

/-- Writing a block over a block of the same length, the array given as a list. -/
theorem wr_mid' {L P Z Q ys : List ℕ} {i : ℕ} (hL : L = P ++ Z ++ Q) (hi : i = P.length)
    (hz : Z.length = ys.length) : wr L.toArray i ys = (P ++ ys ++ Q).toArray := by
  subst hL; exact wr_mid P Z Q ys i hi hz

/-- Two writes filling an array. -/
theorem wr_two (a : Array ℕ) (Y1 Y2 : List ℕ) (h : a.size = Y1.length + Y2.length) :
    wr (wr a 0 Y1) Y1.length Y2 = (Y1 ++ Y2).toArray := by
  have e1 : wr a 0 Y1 = (Y1 ++ a.toList.drop Y1.length ++ []).toArray := by
    simp [wr]
  rw [e1, wr_mid _ _ _ _ _ rfl (by simp [h]), List.append_nil]

/-- Writing a whole array. -/
theorem wr_all (a : Array ℕ) (ys : List ℕ) (h : ys.length = a.size) : wr a 0 ys = ys.toArray := by
  simp [wr, h]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

theorem readRef_eq {s : Store} {env : String → ℕ} {r : Ref} {c : ℕ} {a : Array ℕ}
    (ha : s.lookup r.buf = some a) (hi : r.idx.eval κ env + c ≤ a.size) :
    (readRef κ s env r c : m (List ℕ)) = pure ((a.toList.drop (r.idx.eval κ env)).take c) := by
  simp only [readRef, Store.get, ha, guardM, hi, decide_true, ite_true, LawfulFailure.pure_eq,
    pure_bind]
  rw [read_array a _ c hi]

theorem writeRef_eq {s : Store} {env : String → ℕ} {r : Ref} {ys : List ℕ} {a : Array ℕ}
    {b : Buffer} (ha : s.lookup r.buf = some a) (hb : impl.buffer? r.buf = some b)
    (hi : r.idx.eval κ env + ys.length ≤ a.size) (hw : ∀ y ∈ ys, y < 2 ^ b.width.eval κ env) :
    (writeRef impl κ s env r ys : m Store) = pure (s.put r.buf (wr a (r.idx.eval κ env) ys)) := by
  have hall : (ys.all fun x => decide (x < 2 ^ b.width.eval κ env)) = true := by
    simpa using hw
  simp only [writeRef, Store.get, ha, hb, guardM, hi, decide_true, ite_true, hall,
    LawfulFailure.pure_eq, pure_bind]
  rw [write_array' ys a _ hi]
  rfl

/-- The parameter values of a call. -/
def pvOf (κ : ℕ) (env : String → ℕ) (ps : List Size) : List ℕ := ps.map fun e => e.eval κ env

/-- **A call without inputs and with one output**, written in bounds. -/
theorem run_call_0_1 {op : Op} {ps : List Size} {r : Ref} {s : Store}
    {env : String → ℕ} {Y : List Bool → List ℕ} {a : Array ℕ} {b : Buffer}
    (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : op.component.require (pvOf κ env ps) [] = true)
    (hY : ∀ cs, op.component.meaning (pvOf κ env ps) [] cs = [Y cs])
    (ha : s.lookup r.buf = some a) (hb : impl.buffer? r.buf = some b)
    (hi : ∀ cs, r.idx.eval κ env + (Y cs).length ≤ a.size)
    (hwy : ∀ cs, ∀ y ∈ Y cs, y < 2 ^ b.width.eval κ env) :
    Node.run impl κ H (.call op ps [] [r]) env s =
      H.coins (op.component.randAt (pvOf κ env ps)) >>= fun cs =>
        pure (s.put r.buf (wr a (r.idx.eval κ env) (Y cs))) := by
  rw [Node.run]
  simp only [pvOf] at hreq hY
  simp only [hin, hout, pvOf, List.length_nil, List.length_singleton, and_self, guardM,
    decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, List.zip_nil_left, List.mapM_nil,
    List.all_nil, hreq, hY, List.zip_cons_cons, List.foldlM_cons, List.foldlM_nil, bind_pure]
  congr 1
  funext cs
  rw [writeRef_eq impl κ ha hb (hi cs) (hwy cs)]
  simp only [LawfulFailure.pure_eq]

/-- **A call with one input and one output**, read and written in bounds. -/
theorem run_call_1_1 {op : Op} {ps : List Size} {r0 r : Ref} {s : Store}
    {env : String → ℕ} {p0 : Port} {Y : List Bool → List ℕ} {a0 a : Array ℕ} {b : Buffer}
    (hin : op.component.inputs = [p0]) (hout : op.component.outputs.length = 1)
    (ha0 : s.lookup r0.buf = some a0)
    (hi0 : r0.idx.eval κ env + p0.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a0.size)
    (hw0 : ∀ x ∈ (a0.toList.drop (r0.idx.eval κ env)).take
        (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p0.width.eval 0 (op.component.env (pvOf κ env ps)))
    (hreq : op.component.require (pvOf κ env ps) [(a0.toList.drop (r0.idx.eval κ env)).take
        (p0.count.eval 0 (op.component.env (pvOf κ env ps)))] = true)
    (hY : ∀ cs, op.component.meaning (pvOf κ env ps) [(a0.toList.drop (r0.idx.eval κ env)).take
        (p0.count.eval 0 (op.component.env (pvOf κ env ps)))] cs = [Y cs])
    (ha : s.lookup r.buf = some a) (hb : impl.buffer? r.buf = some b)
    (hi : ∀ cs, r.idx.eval κ env + (Y cs).length ≤ a.size)
    (hwy : ∀ cs, ∀ y ∈ Y cs, y < 2 ^ b.width.eval κ env) :
    Node.run impl κ H (.call op ps [r0] [r]) env s =
      H.coins (op.component.randAt (pvOf κ env ps)) >>= fun cs =>
        pure (s.put r.buf (wr a (r.idx.eval κ env) (Y cs))) := by
  rw [Node.run]
  simp only [pvOf] at hreq hY hi0 hw0
  have hall : ((a0.toList.drop (r0.idx.eval κ env)).take
      (p0.count.eval 0 (op.component.env (ps.map fun e => e.eval κ env)))).all
      (fun x => decide (x < 2 ^ p0.width.eval 0 (op.component.env (ps.map fun e => e.eval κ env))))
      = true := by simpa using hw0
  simp only [hin, hout, pvOf, List.length_singleton, and_self, guardM,
    decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, List.zip_cons_cons, List.zip_nil_left,
    List.mapM_cons, List.mapM_nil, readRef_eq κ ha0 hi0, bind_pure, List.all_cons, List.all_nil,
    hall, Bool.and_true, hreq, hY, List.foldlM_cons, List.foldlM_nil]
  congr 1
  funext cs
  rw [writeRef_eq impl κ ha hb (hi cs) (hwy cs)]
  simp only [LawfulFailure.pure_eq]

/-- **A call with two inputs and one output**, read and written in bounds. -/
theorem run_call_2_1 {op : Op} {ps : List Size} {r0 r1 r : Ref} {s : Store}
    {env : String → ℕ} {p0 p1 : Port} {Y : List Bool → List ℕ} {a0 a1 a : Array ℕ} {b : Buffer}
    (hin : op.component.inputs = [p0, p1]) (hout : op.component.outputs.length = 1)
    (ha0 : s.lookup r0.buf = some a0)
    (hi0 : r0.idx.eval κ env + p0.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a0.size)
    (hw0 : ∀ x ∈ (a0.toList.drop (r0.idx.eval κ env)).take
        (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p0.width.eval 0 (op.component.env (pvOf κ env ps)))
    (ha1 : s.lookup r1.buf = some a1)
    (hi1 : r1.idx.eval κ env + p1.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a1.size)
    (hw1 : ∀ x ∈ (a1.toList.drop (r1.idx.eval κ env)).take
        (p1.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p1.width.eval 0 (op.component.env (pvOf κ env ps)))
    (hreq : op.component.require (pvOf κ env ps)
        [(a0.toList.drop (r0.idx.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
         (a1.toList.drop (r1.idx.eval κ env)).take (p1.count.eval 0 (op.component.env (pvOf κ env ps)))]
        = true)
    (hY : ∀ cs, op.component.meaning (pvOf κ env ps)
        [(a0.toList.drop (r0.idx.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
         (a1.toList.drop (r1.idx.eval κ env)).take (p1.count.eval 0 (op.component.env (pvOf κ env ps)))]
        cs = [Y cs])
    (ha : s.lookup r.buf = some a) (hb : impl.buffer? r.buf = some b)
    (hi : ∀ cs, r.idx.eval κ env + (Y cs).length ≤ a.size)
    (hwy : ∀ cs, ∀ y ∈ Y cs, y < 2 ^ b.width.eval κ env) :
    Node.run impl κ H (.call op ps [r0, r1] [r]) env s =
      H.coins (op.component.randAt (pvOf κ env ps)) >>= fun cs =>
        pure (s.put r.buf (wr a (r.idx.eval κ env) (Y cs))) := by
  rw [Node.run]
  simp only [pvOf] at hreq hY hi0 hw0 hi1 hw1
  have hall0 : ((a0.toList.drop (r0.idx.eval κ env)).take
      (p0.count.eval 0 (op.component.env (ps.map fun e => e.eval κ env)))).all
      (fun x => decide (x < 2 ^ p0.width.eval 0 (op.component.env (ps.map fun e => e.eval κ env))))
      = true := by simpa using hw0
  have hall1 : ((a1.toList.drop (r1.idx.eval κ env)).take
      (p1.count.eval 0 (op.component.env (ps.map fun e => e.eval κ env)))).all
      (fun x => decide (x < 2 ^ p1.width.eval 0 (op.component.env (ps.map fun e => e.eval κ env))))
      = true := by simpa using hw1
  simp only [hin, hout, pvOf, List.length_cons, List.length_nil, List.length_singleton, and_self,
    guardM, decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, List.zip_cons_cons,
    List.zip_nil_left, List.mapM_cons, List.mapM_nil, readRef_eq κ ha0 hi0, readRef_eq κ ha1 hi1,
    bind_pure, List.all_cons, List.all_nil, hall0, hall1, Bool.and_true, Bool.true_and, hreq, hY,
    List.foldlM_cons, List.foldlM_nil]
  congr 1
  funext cs
  rw [writeRef_eq impl κ ha hb (hi cs) (hwy cs)]
  simp only [LawfulFailure.pure_eq]

/-- **A copy**, read and written in bounds. -/
theorem run_copy {d src : Ref} {c : Size} {s : Store} {env : String → ℕ} {a0 a : Array ℕ}
    {b : Buffer} (ha0 : s.lookup src.buf = some a0)
    (hi0 : src.idx.eval κ env + c.eval κ env ≤ a0.size)
    (ha : s.lookup d.buf = some a) (hb : impl.buffer? d.buf = some b)
    (hi : d.idx.eval κ env + c.eval κ env ≤ a.size)
    (hw : ∀ y ∈ (a0.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b.width.eval κ env) :
    (Node.run impl κ H (.copy d src c) env s : m Store) =
      pure (s.put d.buf (wr a (d.idx.eval κ env)
        ((a0.toList.drop (src.idx.eval κ env)).take (c.eval κ env)))) := by
  have hlen : ((a0.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length = c.eval κ env := by
    simp; omega
  rw [Node.run, readRef_eq κ ha0 hi0, LawfulFailure.pure_eq, pure_bind,
    writeRef_eq impl κ ha hb (by rw [hlen]; exact hi) hw]

theorem all_lt_wr {a : Array ℕ} {i B : ℕ} {ys : List ℕ} (ha : ∀ x ∈ a.toList, x < B)
    (hy : ∀ y ∈ ys, y < B) : ∀ x ∈ (wr a i ys).toList, x < B := by
  intro x hx
  simp only [wr, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact ha x (List.mem_of_mem_take hx)
  · exact hy x hx
  · exact ha x (List.mem_of_mem_drop hx)

/-- A full write at index `0`. -/
theorem lookup_full {s s' : Store} {b : String} {y : List ℕ}
    (hq : ∃ a, s.lookup b = some a ∧ s'.lookup b = some (wr a 0 y)) {a : Array ℕ}
    (ha : s.lookup b = some a) (hsz : a.size = y.length) : s'.lookup b = some y.toArray := by
  obtain ⟨a', ha', h'⟩ := hq
  rw [ha] at ha'
  cases ha'
  rw [h', wr_all _ _ hsz.symm]

/-- The elements a reference reads. -/
def rdRef (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) : List ℕ :=
  (((s.lookup r.buf).getD #[]).toList.drop (r.idx.eval κ env)).take c

theorem rdRef_full {s : Store} {env : String → ℕ} {κ : ℕ} {b : String} {a : Array ℕ}
    (ha : s.lookup b = some a) {c : ℕ} (hc : a.size = c) :
    rdRef κ s env { buf := b } c = a.toList := by
  unfold rdRef
  rw [ha]
  change (a.toList.drop 0).take c = a.toList
  simp [← hc]

end SigabaNeo.Circuit.Run
