import Mathlib.Data.List.GetD
import SigabaNeoStd.Encode.Enum

/-! # Indices under list maps, products and concatenation -/

namespace SigabaNeo.Encode

section Generic

variable {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

theorem idxOf_map_eq {f : α → β} (hf : Function.Injective f) {l : List α} {a : α} {y : β}
    (hy : f a = y) : (l.map f).idxOf y = l.idxOf a := by
  subst hy
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · classical
      have : ¬ f x = f a := fun e => h (hf e)
      simp [h, this, ih]

theorem mem_product {l₁ : List α} {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (a, b) ∈ l₁ ×ˢ l₂ :=
  List.mem_product.mpr ⟨ha, hb⟩

theorem idxOf_product {l₁ : List α} {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (l₁ ×ˢ l₂).idxOf (a, b) = l₁.idxOf a * l₂.length + l₂.idxOf b := by
  classical
  induction l₁ with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.product_cons]
    by_cases h : x = a
    · subst h
      rw [List.idxOf_append_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩),
        idxOf_map_eq (Prod.mk_right_injective x) rfl, List.idxOf_cons_self]
      simp
    · have hn : (a, b) ∉ l₂.map (x, ·) := by
        intro hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; exact h (congrArg Prod.fst he)
      have ha' : a ∈ xs := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm h
        · exact e
      rw [List.idxOf_append_of_notMem hn, ih ha', List.length_map,
        List.idxOf_cons_ne _ (fun e => h e), Nat.succ_eq_add_one]
      ring

theorem notMem_map_of {f : α → β} {l : List α} {y : β} (h : ∀ a, f a ≠ y) : y ∉ l.map f :=
  fun hm => by obtain ⟨a, _, e⟩ := List.mem_map.1 hm; exact h a e

end Generic

theorem idxOf_inst {α : Type} [DecidableEq α] {bq : BEq α} [@LawfulBEq α bq] (l : List α) (a : α) :
    @List.idxOf α instBEqOfDecidableEq a l = @List.idxOf α bq a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · simp [h, ih]

theorem ofFn_comp_get {ι α : Type} (l : List ι) (v : ι → α) :
    List.ofFn (fun k : Fin l.length => v (l.get k)) = l.map v := by
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

theorem flatMap_product {α β γ : Type} (la : List α) (lb : List β) (h : α → β → γ) :
    la.flatMap (fun a => lb.map (h a)) = (la ×ˢ lb).map fun p => h p.1 p.2 := by
  induction la with
  | nil => rfl
  | cons a la ih =>
    simp only [List.flatMap_cons, ih, List.product_cons, List.map_append, List.map_map]
    rfl

theorem ofFn_eq_range {α : Type} (n : ℕ) (g : ℕ → α) :
    List.ofFn (fun j : Fin n => g j) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem product_eq_flatMap {α β : Type} (la : List α) (lb : List β) :
    la ×ˢ lb = la.flatMap fun a => lb.map fun b => (a, b) := by
  rw [flatMap_product]
  simp

theorem map_sprod {α β γ : Type} (la : List α) (lb : List β) (g : α × β → γ) :
    (la ×ˢ lb).map g = la.flatMap fun a => lb.map fun b => g (a, b) :=
  (flatMap_product la lb fun a b => g (a, b)).symm

theorem range_mul (a b : ℕ) :
    List.range (a * b) = (List.range a).flatMap fun i => (List.range b).map fun j => i * b + j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp

theorem prod_idx {α β : Type} {A : List α} {B : List β} {pa : α → ℕ} {pb : β → ℕ} {na nb n : ℕ}
    (hA : A.map pa = List.range na) (hB : B.map pb = List.range nb) (hn : n = na * nb) :
    (A ×ˢ B).map (fun x => pa x.1 * nb + pb x.2) = List.range n := by
  subst hn
  rw [range_mul, ← hA, List.flatMap_map]
  refine (flatMap_product A B (fun a b => pa a * nb + pb b)).symm.trans ?_
  congr 1
  funext a
  rw [← hB, List.map_map]
  rfl

theorem map_range_idx {ι α : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n)
    (h : ℕ → α) : (List.range n).map h = E.map fun x => h (pos x) := by
  rw [← hE, List.map_map]
  rfl

theorem getD_idx {ι α : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n)
    (f : ι → α) (d : α) {x : ι} (hx : x ∈ E) : (E.map f).getD (pos x) d = f x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hp : pos E[i] = i := by
    have h1 : (E.map pos)[i]'(by simpa using hi) = (List.range n)[i]'(by
      rw [← hE]; simpa using hi) := by simp only [hE]
    simpa using h1
  rw [hp, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem length_idx {ι : Type} {E : List ι} {pos : ι → ℕ} {n : ℕ} (hE : E.map pos = List.range n) :
    E.length = n := by
  have := congrArg List.length hE
  simpa using this

end SigabaNeo.Encode
