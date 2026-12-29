import SigabaNeoStd.Circuit.Direct.Compiler.Heap

/-! Wiring the ports of a component. Port order and bit order agree
with the kernel certificate on every shaped input, including width zero. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false

variable {ops : Nat}

abbrev Sizes := String → Nat
def reads (xs : List Row) (x : Bus) := xs.map fun a => a.read x

def fetch (s : Heap) (k : Nat) (env e : Sizes) (l : List (Port × Ref)) : Option (List Row) :=
  l.mapM fun (p,r) => s.load k env r (p.count.eval 0 e)

theorem fetch_ok (s : Heap) (k : Nat) (env e : Sizes) (l : List (Port × Ref)) (x : Bus) :
    (l.mapM fun (p,r) => readRef (m := Exec ops) k (s.read x) env r (p.count.eval 0 e)) =
    fromOption ((fetch s k env e l).map fun xs => reads xs x) := by
  induction l with
  | nil => simp [fetch,reads,fromOption]
  | cons pr l ih =>
    rcases pr with ⟨p,r⟩
    rw [List.mapM_cons,ih]
    dsimp only
    rw [Heap.load_ok]
    unfold fetch
    rw [List.mapM_cons]
    cases hf : s.load k env r (p.count.eval 0 e) <;>
      cases ht : l.mapM (m := Option) (fun (p,r) => s.load k env r (p.count.eval 0 e)) <;>
      simp [fromOption,hf,reads]

def Sized (e : Sizes) (ps : List Port) (xs : List Row) : Prop :=
  List.Forall₂ (fun p a => a.size = p.count.eval 0 e) ps xs

theorem fetch_size {s : Heap} {k : Nat} {env e : Sizes} {ps : List Port} {rs : List Ref}
    (hs : rs.length = ps.length) {xs : List Row}
    (h : fetch s k env e (ps.zip rs) = some xs) : Sized e ps xs := by
  induction ps generalizing xs rs with
  | nil =>
    simp [fetch] at h
    subst xs
    exact .nil
  | cons p ps ih =>
    cases rs with
    | nil => simp at hs
    | cons r rs =>
      simp only [fetch,List.zip_cons_cons,List.mapM_cons] at h
      cases hg : s.load k env r (p.count.eval 0 e) with
      | none => simp [hg] at h
      | some a =>
        cases ht : fetch s k env e (ps.zip rs) with
        | none => unfold fetch at ht; simp [hg,ht] at h
        | some ys =>
          have eq := ht
          unfold fetch at eq
          simp [hg,eq] at h
          subst xs
          exact .cons (Heap.load_size hg) (ih (by simpa using hs) ht)

def within (e : Sizes) (ps : List Port) (xs : List (List Nat)) :=
  (ps.zip xs).all fun (p,as) => as.all (fun a => a < 2^p.width.eval 0 e)

def checks (e : Sizes) (ps : List Port) (xs : List Row) :=
  (ps.zip xs).foldr (fun (p,a) b =>
    let w := p.width.eval 0 e
    if a.width ≤ w then b else band (a.fits w) b) (constant 1)

theorem checks_ok (e : Sizes) (ps : List Port) (xs : List Row) (x : Bus) :
    (checks e ps xs).run x 0 = within e ps (reads xs x) := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => simp [checks,within,reads,constant_run]
    | cons a xs =>
      simp only [checks,within,reads,List.map_cons,List.zip_cons_cons,List.foldr_cons,
        List.all_cons] at ih ⊢
      split
      · rename_i h
        have hv := a.fits_ok x (p.width.eval 0 e)
        rw [Row.fits,ite_eq_left h] at hv
        rw [← hv,ih]
        rfl
      · rw [band_bit,Row.fits_ok,ih]

theorem shaped {d : Component} {args : List Nat} {xs : List Row} {x : Bus}
    (h : Sized (d.env args) d.inputs xs)
    (b : within (d.env args) d.inputs (reads xs x) = true) :
    d.Shaped args d.inputs (reads xs x) := by
  have aux {ps : List Port} {ys : List Row} (ht : Sized (d.env args) ps ys) :
      ∀ p ∈ ps.zip (reads ys x), p.2.length = p.1.count.eval 0 (d.env args) := by
    induction ht with
    | nil => simp
    | cons he _ ih =>
      simp only [reads,List.map_cons,List.zip_cons_cons,List.mem_cons] at ih ⊢
      rintro p (rfl|hp)
      · exact (Row.length _ _).trans he
      exact ih p hp
  refine ⟨by simp [reads,List.Forall₂.length_eq h],?_⟩
  intro p hp
  refine ⟨aux h p hp,?_⟩
  have he := List.all_eq_true.mp b p hp
  simpa using he

def loadRoute (e : Sizes) (ps : List Port) (xs : List Row) (tail : Route) : Route :=
  (ps.zip xs).foldr (fun (p,a) rest =>
    let w := p.width.eval 0 e
    append (p.count.eval 0 e*w) (a.pack w) rest) tail

theorem route_ok {e : Sizes} {ps : List Port} {xs : List Row} {tail : Route} {cs : List Bool}
    (h : Sized e ps xs) (x : Bus) (he : Pin.read x ∘ tail = stream cs) :
    Pin.read x ∘ loadRoute e ps xs tail = inputs e ps (reads xs x) cs := by
  induction h with
  | nil => exact he
  | @cons p a ps xs ha _ ih =>
    simp only [loadRoute,inputs,reads,List.map_cons,List.zip_cons_cons,List.foldr_cons] at ih ⊢
    rw [append_read,ih,← ha]
    funext i
    by_cases ht : i < a.size*p.width.eval 0 e
    · rw [append_left ht,append_left ht,Function.comp_apply,a.pack_at _ _ i ht]
    · simp only [append,ite_eq_right ht]

def rows (e : Sizes) (start : Nat) : List Port → List Row
  | [] => []
  | p :: ps =>
    let w := p.width.eval 0 e
    let n := p.count.eval 0 e
    ⟨n,w,fun j => pins (start+j*w)⟩ :: rows e (start+n*w) ps

def span (e : Sizes) (ps : List Port) :=
  (ps.map fun p => p.count.eval 0 e * p.width.eval 0 e).sum

@[simp] theorem rows_length (e : Sizes) (start : Nat) (ps : List Port) :
    (rows e start ps).length = ps.length := by
  induction ps generalizing start <;> simp_all [rows]

theorem rows_ok (e : Sizes) (ps : List Port) (x y : Bus) (start n : Nat)
    (h : start+span e ps ≤ n) :
    reads (rows e start ps) (append n x y) = outputs e x start ps := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    let w := p.width.eval 0 e
    let m := p.count.eval 0 e
    have hs : start+(m*w+span e ps) ≤ n := h
    simp only [rows,reads,List.map_cons,outputs] at ih ⊢
    rw [ih _ (by rw [Nat.add_assoc]; exact hs)]
    congr 1
    apply List.map_congr_left
    intro j hj
    have h' := List.mem_range.mp hj
    apply bits_eq
    intro i hi
    have hi' : j*w+i < m*w := word_index h' hi
    change append n x y (start+j*w+i) = _
    exact append_left (by omega : start+j*w+i < n)

end SigabaNeo.Circuit.Direct.Compiler
