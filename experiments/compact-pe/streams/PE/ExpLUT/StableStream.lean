import PE.ExpLUT.StableMachine

/-! # In-order bit stream and exact running time of the outward sweep -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

variable (p r : Word)

theorem discard (u : Option Bool) (a b c d x : Word) (f g z : Bool) (s : List Source) :
    step (front p r u a b c d x [] ((f,g,z)::s)) =
      front p r none a b (c++[f]) (d++[g]) (x++[z]) [] s := by
  simp only [front,List.map_cons,List.map_nil,List.append_nil,
    List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
    Nat.cast_add,Nat.cast_one]
  exact transition p r (u := idle) (v := idle) (w := right)
    (readEnd _) rfl (readNext _ _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem readSource (a b c d x : Word) (i j f g z : Bool)
    (t : List Target) (s : List Source) (hd : d.length = c.length) (hx : x.length = c.length) :
    step (front p r none a b c d x ((i,j)::t) ((f,g,z)::s)) =
      front p r (if f ^^ g then some z else none) a b (c++[f]) (d++[g]) (x++[z]) ((i,j)::t) s := by
  simp only [front,List.map_cons,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton,Nat.cast_add,Nat.cast_one]
  refine transition p r (u := idle) (v := idle) (w := right) (D := some g) (X := some z)
    (readNext _ _ _) rfl (readNext _ _ _) ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [← hd]; exact readNext _ _ _
  · rw [← hx]; exact readNext _ _ _
  · rfl

def takeValue (i j : Bool) (u : Option Bool) := if i ^^ j then u.getD false else false

def pending (i j : Bool) (u : Option Bool) := if i ^^ j then none else u

theorem writeTarget (u : Option Bool) (a b c d x : Word) (i j : Bool)
    (t : List Target) (s : List Source) (hb : b.length = a.length)
    (ready : u ≠ none ∨ s = []) :
    step (front p r u a b c d x ((i,j)::t) s) =
      front p r (pending i j u) (a++[takeValue i j u]) (b++[j]) c d x t s := by
  simp only [front,List.map_cons,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton,Nat.cast_add,Nat.cast_one]
  refine transition p r (u := emit (takeValue i j u)) (v := right) (w := idle)
    (B := some j) (readNext _ _ _) ?_ rfl rfl rfl ?_ (overwrite _ _ _ _) rfl rfl rfl rfl rfl rfl rfl
  · rw [← hb]; exact readNext _ _ _
  · cases u with
    | none =>
      have eq := ready.resolve_left (not_not.mpr rfl)
      subst s
      simp only [List.map_nil,List.append_nil,readEnd]
      cases i <;> cases j <;> rfl
    | some u =>
      cases tapeOfList (c ++ s.map Prod.fst) (c.length : ℤ) <;> cases i <;> cases j <;> rfl

theorem advance (t : List Target) (s : List Source) (u : Option Bool) (a b c d x : Word)
    (hb : b.length = a.length) (hd : d.length = c.length) (hx : x.length = c.length) :
    step^[t.length+s.length+1] (front p r u a b c d x t s) =
      atEnd p r (a ++ scatter t (u.toList ++ gather s)) (b ++ t.map Prod.snd)
        (c ++ s.map Prod.fst) (d ++ s.map (fun e => e.2.1)) (x ++ s.map (fun e => e.2.2)) := by
  induction t generalizing s u a b c d x with
  | nil =>
    induction s generalizing u c d x with
    | nil => simp [scatter,finish]
    | cons m s ih =>
      obtain ⟨f,g,z⟩ := m
      rw [List.length_cons,← Nat.add_assoc,Function.iterate_succ_apply,discard]
      simpa [scatter] using ih none (c++[f]) (d++[g]) (x++[z])
        (by simp [hd]) (by simp [hx])
  | cons h t ih =>
    obtain ⟨i,j⟩ := h
    induction s generalizing u c d x with
    | nil =>
      rw [List.length_cons,Nat.add_right_comm t.length 1,Function.iterate_succ_apply,writeTarget p r u a b c d x i j t [] hb (.inr rfl)]
      have ht : u.toList.tail = [] := by cases u <;> rfl
      by_cases sel : i = j <;> simpa [scatter,takeValue,pending,gather,sel,ht] using
        ih [] (pending i j u) (a++[takeValue i j u]) (b++[j]) c d x (by simp [hb]) hd hx
    | cons m s is =>
      obtain ⟨f,g,z⟩ := m
      cases u with
      | none =>
        rw [List.length_cons (a := (f,g,z)),← Nat.add_assoc,Function.iterate_succ_apply,
          readSource _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hx]
        by_cases sel : f = g <;> simpa [gather,sel] using
          is (if f ^^ g then some z else none) (c++[f]) (d++[g]) (x++[z])
            (by simp [hd]) (by simp [hx])
      | some v =>
        rw [List.length_cons,Nat.add_right_comm t.length 1,Function.iterate_succ_apply,
          writeTarget p r (some v) a b c d x i j t ((f,g,z)::s) hb (.inl (by simp))]
        by_cases sel : i = j <;> simpa [scatter,takeValue,pending,sel] using
          ih ((f,g,z)::s) (pending i j (some v)) (a++[takeValue i j (some v)]) (b++[j]) c d x
            (by simp [hb]) hd hx

end AdvancedCryptography.ExpLUT.Arch.StableRoute
