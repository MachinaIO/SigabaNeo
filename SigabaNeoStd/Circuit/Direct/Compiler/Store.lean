import SigabaNeoStd.Circuit.Direct.Compiler.Relation
import SigabaNeoStd.Circuit.Direct.Compiler.Width
import SigabaNeoStd.Circuit.Run

/-! A store invariant for the wiring semantics. Public address failures
are retained. All the value-dependent width checks of the reference
semantics follow from the widths of the actual wires. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Ops
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store}

def Fits (w : Nat) (xs : List Nat) := ∀ x ∈ xs, x < 2^w

def Bounded (g : Implementation) (κ : Nat) (e : WiringEnv) (s : Store) : Prop :=
  ∀ b a, s.lookup b = some a →
    ∃ buf, g.buffer? b = some buf ∧ Fits (buf.width.eval κ e) a.toList

theorem Bounded.put (hs : Bounded g κ e s) {b : String} {a : Array Nat}
    {buf : Buffer} (hb : g.buffer? b = some buf) (h : Fits (buf.width.eval κ e) a.toList) :
    Bounded g κ e (s.put b a) := by
  intro x z hz
  rw [Store.lookup_put] at hz
  split at hz
  · rename_i hx
    subst x
    cases h' : s.lookup b <;> simp [h'] at hz
    subst z
    exact ⟨buf,hb,h⟩
  · exact hs x z hz

theorem Bounded.bindVar_iff {i : String} (hi : stable g i = true) (j : Nat) :
    Bounded g κ (bindVar e i j) s ↔ Bounded g κ e s := by
  have w {b : String} {u : Buffer} (hu : g.buffer? b = some u) :=
    stable_width hi (List.mem_of_find?_eq_some hu) κ e j
  constructor <;> intro h b a ha <;> obtain ⟨u,hu,ht⟩ := h b a ha
  · exact ⟨u,hu,by rwa [w hu] at ht⟩
  · exact ⟨u,hu,by rwa [w hu]⟩

private theorem zeros (g : Implementation) (κ : Nat) (e : WiringEnv) :
    Bounded g κ e (g.buffers.map fun b => (b.name,Array.replicate (b.length.eval κ e) 0)) := by
  intro b a ha
  unfold Implementation.buffer?
  generalize g.buffers = bs at *
  induction bs with
  | nil => simp at ha
  | cons buf bs ih =>
    simp only [List.map_cons,List.lookup_cons] at ha
    rw [List.find?_cons]
    by_cases h : b = buf.name
    · subst b
      simp only [beq_self_eq_true,Option.some.injEq] at ha
      subst a
      exact ⟨buf,by simp,by simp [Fits]⟩
    · have h' : (b == buf.name) = false := by simpa using h
      have h'' : (buf.name == b) = false := by simpa using Ne.symm h
      simp only [h'] at ha
      simpa only [h'',Bool.false_eq_true,↓reduceIte] using ih ha

theorem init_ok (g : Implementation) (κ : Nat) (names : List String) (args : List (Array Nat))
    (h : g.inputsFit κ names args = true) :
    Bounded g κ (g.sizeEnv κ) (g.initStore κ names args) := by
  unfold Implementation.inputsFit at h
  unfold Implementation.initStore
  have hz := zeros g κ (g.sizeEnv κ)
  generalize names.zip args = l at *
  generalize g.buffers.map _ = s at hz ⊢
  induction l generalizing s with
  | nil => exact hz
  | cons ba l ih =>
    rcases ba with ⟨b,a⟩
    rw [List.all_cons,Bool.and_eq_true] at h
    apply ih h.2
    have hb := h.1
    dsimp only at hb
    cases ht : g.buffer? b with
    | none => simp [ht] at hb
    | some buf =>
      rw [ht, Bool.and_eq_true] at hb
      exact hz.put ht (fun x hx => of_decide_eq_true (List.all_eq_true.mp hb.2 x hx))

def Loaded (g : Implementation) (κ : Nat) (e : WiringEnv) (r : Ref) (n : Nat)
    (xs : List Nat) : Prop := xs.length = n ∧ Fits (widthAt g κ e r) xs

theorem read_option (hs : Bounded g κ e s) (r : Ref) (n : Nat) :
    match readRef (m := Option) κ s e r n with
    | none => (readRef (m := Exec ops) κ s e r n) = failure
    | some xs => (readRef (m := Exec ops) κ s e r n) = pure xs ∧ Loaded g κ e r n xs := by
  simp only [readRef,Store.get]
  cases ha : s.lookup r.buf with
  | none => simp
  | some a =>
    obtain ⟨buf,hb,hx⟩ := hs _ _ ha
    by_cases h : r.idx.eval κ e + n ≤ a.size
    · simp only [pure_bind,guardM,decide_eq_true h,↓reduceIte]
      refine ⟨rfl,by simp,?_⟩
      rw [widthAt,hb,read_array a _ _ h]
      exact fun x hi => hx x (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    · simp [guardM,h]

theorem read_ok (hs : Bounded g κ e s) (r : Ref) (n : Nat) :
    Related (ops := ops) (Loaded g κ e r n) (readRef κ s e r n) (readRef κ s e r n) := by
  have h := read_option (ops := ops) hs r n
  cases hr : readRef (m := Option) κ s e r n <;> rw [hr] at h
  case none => rw [show readRef (m := Exec ops) κ s e r n = failure from h]; exact .fail
  case some xs =>
    obtain ⟨hh,hl⟩ := h
    rw [hh]
    exact .ret hl

theorem write_ok (hs : Bounded g κ e s) (r : Ref) {ys : List Nat}
    (hy : Fits (widthAt g κ e r) ys) :
    Related (ops := ops) (Bounded g κ e) (storeWires κ s e r ys) (writeRef g κ s e r ys) := by
  simp only [storeWires,writeRef,Store.get]
  cases ha : s.lookup r.buf with
  | none => simp only [failure_bind]; exact .fail
  | some a =>
    obtain ⟨buf,hb,hx⟩ := hs _ _ ha
    simp only [widthAt,hb,Option.map_some,Option.getD_some] at hy
    have hall : ys.all (· < 2^buf.width.eval κ e) = true :=
      List.all_eq_true.mpr fun y h => decide_eq_true (hy y h)
    by_cases h : r.idx.eval κ e + ys.length ≤ a.size
    · simp only [hb,pure_bind,hall,guardM,decide_eq_true h,↓reduceIte]
      apply Related.ret
      rw [write_array ys _ _ h]
      apply hs.put hb
      rw [List.toList_toArray]
      intro x hx'
      simp only [List.mem_append] at hx'
      rcases hx' with (hx'|hx')|hx'
      · exact hx x (List.mem_of_mem_take hx')
      · exact hy x hx'
      · exact hx x (List.mem_of_mem_drop hx')
    · simp only [hb,pure_bind,guardM,decide_eq_false h,Bool.false_eq_true,↓reduceIte,failure_bind]
      exact .fail

end SigabaNeo.Circuit.Direct.Compiler
