import SigabaNeoStd.Circuit.Direct.Compiler.Row
import SigabaNeoStd.Circuit.Direct.Compiler.Packet

/-! Array operations on physical wire locations. The proofs use the
same bounds, element widths and sequential writes as the registry. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib Block Ops
set_option autoImplicit false

abbrev Exec (ops : Nat) := OptionT (ProbOracleComp (Program.Spec ops))
variable {ops : Nat} {α β : Type}

noncomputable def finish (p : Exec ops α) (k : α → Process ops) : Process ops :=
  p.run >>= fun | none => pure [] | some y => k y

@[simp] theorem finish_pure (a : α) (k : α → Process ops) :
    finish (pure a) k = k a := by simp [finish]

@[simp] theorem finish_failure (k : α → Process ops) :
    finish failure k = .pure [] := by simp [finish]

theorem finish_bind (p : Exec ops α) (f : α → Exec ops β) (k : β → Process ops) :
    finish (p >>= f) k = finish p (fun v => finish (f v) k) := by
  simp only [finish,OptionT.run_bind,Option.elimM,bind_assoc]
  congr 1
  funext a
  cases a <;> simp

@[simp] theorem finish_lift (p : ProbOracleComp (Program.Spec ops) α) (k : α → Process ops) :
    finish (OptionT.lift p) k = p >>= k := by simp [finish,OptionT.lift]

theorem failure_bind (f : α → Exec ops β) : (failure >>= f) = failure := by
  apply OptionT.ext
  simp

noncomputable def fromOption (v : Option α) : Exec ops α :=
  match v with
  | some a => pure a
  | none => failure

theorem fromOption_bind (v : Option α) (f : α → Option β) :
    fromOption (ops := ops) (v >>= f) = fromOption v >>= fun x => fromOption (f x) := by
  cases v <;> simp [fromOption]

abbrev Heap := List (String × Row)

namespace Heap

def read (s : Heap) (x : Bus) : Store :=
  s.map fun (b,r) => (b,(r.read x).toArray)

def shift (s : Heap) (n : Nat) : Heap :=
  s.map fun (b,r) => (b,r.shift n)

def put (s : Heap) (b : String) (r : Row) : Heap :=
  s.map fun (name,a) => if name = b then (name,r) else (name,a)

@[simp] theorem read_shift (s : Heap) (n : Nat) (y x : Bus) :
    (s.shift n).read (append n y x) = s.read x := by
  simp [read,shift,Function.comp_def]

@[simp] theorem read_put (s : Heap) (b : String) (r : Row) (x : Bus) :
    (s.put b r).read x = (s.read x).put b (r.read x).toArray := by
  simp only [read,put,Store.put,List.map_map]
  apply List.map_congr_left
  rintro ⟨c,y⟩ _
  simp
  split <;> rfl

@[simp] theorem lookup_read (s : Heap) (x : Bus) (name : String) :
    (s.read x).lookup name = (s.lookup name).map fun r => (r.read x).toArray := by
  induction s with
  | nil => rfl
  | cons item s ih =>
    rcases item with ⟨a,r⟩
    simp only [read,List.map_cons,List.lookup_cons] at *
    split <;> simp [ih]

def load (s : Heap) (k : Nat) (env : String → Nat) (r : Ref) (n : Nat) : Option Row := do
  let a ← s.lookup r.buf
  let i := r.idx.eval k env
  if i+n ≤ a.size then some (a.slice i n) else none

theorem load_size {s : Heap} {k n : Nat} {env : String → Nat} {r : Ref} {a : Row}
    (h : s.load k env r n = some a) : a.size = n := by
  unfold load at h
  cases e : s.lookup r.buf <;> simp [e] at h
  rw [← h.2]; rfl

theorem load_ok (s : Heap) (k : Nat) (env : String → Nat) (r : Ref) (n : Nat) (x : Bus) :
    readRef (m := Exec ops) k (s.read x) env r n =
      fromOption ((s.load k env r n).map fun a => a.read x) := by
  simp only [readRef,Store.get,lookup_read,load]
  cases h : s.lookup r.buf with
  | none => simp [fromOption]
  | some a =>
    by_cases he : r.idx.eval k env+n ≤ a.size
    · have he' := read_array (a.read x).toArray (r.idx.eval k env) n (by simpa using he)
      simp only [Option.map_some,pure_bind,guardM,List.size_toArray,Row.length,he,decide_true,
        ↓reduceIte,he',Option.bind_eq_bind,Option.bind_some,
        Row.read_slice a _ _ _ he]
      rfl
    · simp [he,guardM,fromOption]

def write (g : Implementation) (k : Nat) (env : String → Nat) (s : Heap)
    (r : Ref) (a : Row) (cont : Heap → Packet) : Packet :=
  match s.lookup r.buf, g.buffer? r.buf with
  | some old, some b =>
    let i := r.idx.eval k env
    if i+a.size ≤ old.size then
      let next := cont (s.put r.buf (old.patch i a))
      let w := b.width.eval k env
      if a.width ≤ w then next else next.check (a.fits w) false
    else .reject
  | _, _ => .reject

theorem write_ok (g : Implementation) (k : Nat) (env : String → Nat) (s : Heap)
    (r : Ref) (a : Row) (cont : Heap → Packet) (x : Bus) (rs : Replies)
    (next : Store → Process ops)
    (h : ∀ s' : Heap, (cont s').Realizes x rs (next (s'.read x))) :
    (write g k env s r a cont).Realizes x rs
      (finish (writeRef g k (s.read x) env r (a.read x)) next) := by
  simp only [writeRef,Store.get,lookup_read,write]
  cases hm : s.lookup r.buf with
  | none => simp;exact Packet.reject_ok _ _
  | some old =>
    cases hb : g.buffer? r.buf with
    | none => simp;exact Packet.reject_ok _ _
    | some b =>
      generalize r.idx.eval k env = i
      by_cases hi : i+a.size ≤ old.size
      · have hw := write_array (a.read x) (old.read x).toArray i (by simpa using hi)
        rw [List.toList_toArray,Row.length,← Row.read_patch old a x i hi] at hw
        have hh := h (s.put r.buf (old.patch i a))
        rw [read_put] at hh
        have ok : decide (i+(a.read x).length ≤ (old.read x).toArray.size) = true := by simpa using hi
        simp only [Option.map_some,pure_bind,ok,guardM,↓reduceIte,hi]
        generalize b.width.eval k env = w
        have eq := a.fits_ok x w
        by_cases hv : a.width ≤ w
        · have e : ((a.read x).all fun v => v < 2^w) = true := by
            rw [← eq,Row.fits,ite_eq_left hv];rfl
          simp only [hv,↓reduceIte,e,pure_bind,hw,finish_pure]
          exact hh
        · simp only [hv,↓reduceIte]
          cases he : (a.read x).all (fun v => v < 2^w) with
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte,failure_bind,finish_failure]
            exact .done (Packet.stopped _ false (eq.trans he))
          | true =>
            simp only [↓reduceIte,pure_bind,hw,finish_pure]
            exact Packet.proceed false (eq.trans he) hh
      · simp [hi,guardM]
        exact Packet.reject_ok _ _

def save (g : Implementation) (k : Nat) (env : String → Nat) (s : Heap)
    (writes : List (Ref × Row)) (cont : Heap → Packet) : Packet :=
  writes.foldr (fun (r,a) f m => write g k env m r a f) cont s

theorem save_ok (g : Implementation) (k : Nat) (env : String → Nat) (s : Heap)
    (writes : List (Ref × Row)) (cont : Heap → Packet) (x : Bus) (rs : Replies)
    (next : Store → Process ops)
    (h : ∀ s' : Heap, (cont s').Realizes x rs (next (s'.read x))) :
    (save g k env s writes cont).Realizes x rs
      (finish (writes.foldlM (fun m (r,a) => writeRef g k m env r (a.read x)) (s.read x)) next) := by
  induction writes generalizing s with
  | nil => simpa [save] using h s
  | cons p ps ih =>
    rcases p with ⟨r,a⟩
    rw [List.foldlM_cons,finish_bind]
    exact write_ok g k env s r a _ x rs _ ih

end Heap
end SigabaNeo.Circuit.Direct.Compiler
