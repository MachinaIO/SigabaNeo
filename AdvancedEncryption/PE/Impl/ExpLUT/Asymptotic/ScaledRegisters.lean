import PE.Impl.ExpLUT.Asymptotic.ResourceScale
import PE.Impl.ExpLUT.Prog.RedKeyC3MA

/-! Transport of affine register bounds under a polynomial change in word lengths. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
open AdvancedEncryption.ExpLUT.Prog.RedKeyC4

def entry (b : ℕ) (e : C4E) : C4E :=
  ⟨lift b e.a, e.src.map fun (s,m,d) => (s,lift b m,lift b d)⟩

def transform (b : ℕ) (t : C4T) : C4T := t.map fun (r,e) => (r,entry b e)
def box (b : ℕ) (E : List ℕ) := E.map (lift b)

@[simp] theorem entry_id (b r : ℕ) : entry b (c4Id r) = c4Id r := by simp [entry,c4Id]
@[simp] theorem get_transform (b : ℕ) (t : C4T) (r : ℕ) :
    tget (transform b t) r = entry b (tget t r) := by
  induction t with
  | nil => simp [transform,tget]
  | cons p t ih =>
    rcases p with ⟨i,e⟩
    simp only [transform,List.map_cons,tget] at ih ⊢
    split <;> simp_all
@[simp] theorem get_transform' (b : ℕ) (t : C4T) (s : ℕ) :
    tget' (transform b t) s = entry b (tget' t s) := by
  unfold tget'; split <;> simp [entry]
@[simp] theorem keys_transform (b : ℕ) (t : C4T) : keys (transform b t) = keys t := by
  simp [keys,transform,List.map_map,Function.comp_def]
@[simp] theorem bx_box (b : ℕ) (E : List ℕ) (r : Fin 64) : bx (box b E) r = lift b (bx E r) := by
  simp only [bx,box,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases E[r.val]? <;> simp
@[simp] theorem lget_box (b : ℕ) (E : List ℕ) (s : ℕ) : lget (box b E) s = lift b (lget E s) := by
  unfold lget; split_ifs with h
  · exact bx_box b E ⟨s,h⟩
  · simp

theorem ev_bound {b : ℕ} (hb : 0 < b) (e : C4E) {x y : Fin 64 → ℕ}
    (hx : ∀ r, x r ≤ lift b (y r)) : (entry b e).ev x ≤ lift b (e.ev y) := by
  rcases e with ⟨a, _ | ⟨s,m,d⟩⟩
  · exact le_rfl
  · simp only [entry,C4E.ev,Option.map_some, max_eq hb]
    apply max_le_max le_rfl
    have hh : xN x s ≤ lift b (xN y s) := by unfold xN; split <;> simp_all
    exact (Nat.add_le_add_right ((Nat.mul_le_mul_left _ hh).trans (mul hb m _)) _).trans (add hb _ _)

theorem mapped_output {b} (hb : 0 < b) (t : C4T) {x y : Fin 64 → ℕ}
    (h : ∀ i, x i ≤ lift b (y i)) : ∀ i, tAp (transform b t) x i ≤ lift b (tAp t y i) := by
  intro i; simpa only [tAp,get_transform] using ev_bound hb (tget t i.val) h

private theorem comp_entry {b} (hb : 0 < b) (t : C4T) (e : C4E) (x : Fin 64 → ℕ) :
    (entry b e).ev (tAp (transform b t) x) ≤ (entry b (e.comp t)).ev x := by
  rcases e with ⟨a, _ | ⟨s,m,d⟩⟩
  · exact le_rfl
  simp only [C4E.comp,entry,C4E.ev,Option.map_some,xN_tAp,get_transform']
  generalize tget' t s = f
  rcases f with ⟨fa, _ | ⟨s',m',d'⟩⟩
  · simp only [entry,C4E.ev,Option.map_none,max_eq hb]
    exact max_le_max le_rfl ((Nat.add_le_add_right (mul hb m fa) _).trans (add hb _ _))
  · simp only [entry,C4E.ev,Option.map_some,max_eq hb,mul_max',Nat.mul_add,Nat.add_max_add_right]
    have u := (Nat.add_le_add_right (mul hb m fa) _).trans (add hb _ d)
    have v := (Nat.add_le_add_right (mul hb m d') _).trans (add hb _ d)
    have w := Nat.mul_le_mul_right (xN x s') (mul hb m m')
    rw [← Nat.mul_assoc] at *
    omega

theorem comp_bound {b} (hb : 0 < b) (p q : C4T) (x : Fin 64 → ℕ) :
    tAp (transform b q) (tAp (transform b p) x) ≤ tAp (transform b (tcomp p q)) x := by
  intro r
  simp only [tAp,get_transform,tcomp,tget_tmk,kmem_kunion]
  split_ifs with h
  · exact comp_entry hb p _ x
  · simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h
    simp only [tget_not_key _ _ h.1,entry_id,ev_c4Id,tAp,get_transform,tget_not_key _ _ h.2,le_refl]

end AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
