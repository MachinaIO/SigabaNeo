import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Retry

/-!
# Placing a digit after the core prefix

The split point is the public number of core digits. All following
digits retain their original sample order.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Lattices.Trapdoor.MP12

variable {C : Context} {r : C.Input} {n k : ℕ} {α : Type}

def insertAfter {β : Type*} (n k : ℕ) (z : β) (v : Fin (n+k) → β) : Fin (n+(k+1)) → β :=
  Fin.append (fun i : Fin n ↦ v (i.castAdd k))
    (Fin.cons z (fun i : Fin k ↦ v (i.natAdd n)))

theorem insertAfter_append {β : Type*} (x : Fin n → β) (y : Fin k → β) (z : β) :
    insertAfter n k z (Fin.append x y) = Fin.append x (Fin.cons z y) := by
  simp only [insertAfter, Fin.append_left, Fin.append_right]

def insertDigit (n k : ℕ) (v : Result C (n+k)) (x : Word C 128) : Result C (n+(k+1)) :=
  v.share x fun y z ↦
    (flagWord (ok y)).cat (tabulate (n+(k+1)) (insertAfter n k (z.slice 0 64)
      (fun i ↦ atBlock (values y) 64 i.val)))

theorem Stores.insert {v : Result C (n+k)} {x : Word C 128} {z : ℤ} {out : Option α}
    {f : ZV (n+(k+1)) → α} (h : Stores r v (fun y ↦ f (insertAfter n k z y)) out)
    (hx : x.bits r = BitVec.ofInt 128 z) : Stores r (insertDigit n k v x) f out := by
  unfold insertDigit
  obtain ⟨D,s,y,j,hy,hj,he⟩ := share_view v x
    (fun y j ↦ (flagWord (ok y)).cat (tabulate (n+(k+1)) (insertAfter n k (j.slice 0 64)
      (fun i ↦ atBlock (values y) 64 i.val)))) r
  have hs := h.transport hy
  refine Stores.transport ?_ he
  refine ⟨by rw [ok_cat]; exact hs.1, ?_⟩
  intro a ha
  obtain ⟨b,hb,hv⟩ := hs.2 a ha
  refine ⟨insertAfter n k z b,hb,?_⟩
  have ht : (tabulate (n+(k+1)) (insertAfter n k (j.slice 0 64)
      (fun i ↦ atBlock (values y) 64 i.val))).bits s =
      arrayBits (n+(k+1)) (fun i ↦ BitVec.ofInt 64 (insertAfter n k z b i)) := by
    apply tabulate_eq
    intro i
    unfold insertAfter
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left, atBlock_eq, hv]
    | right i =>
      rw [Fin.append_right, Fin.append_right]
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, Word.bits_slice, hj, hx, low_signed _ (by decide), Fin.cons_zero]
      | succ i => rw [Fin.cons_succ, atBlock_eq, hv, Fin.cons_succ]
  intro i
  rw [values_cat, ht]
  exact arrayBits_at _ _

theorem insertAfter_end (x : ZV n) (z : ℤ) : insertAfter n 0 z x = Fin.snoc x z := by
  rw [insertAfter, Fin.snoc_eq_append]
  have he : (fun i : Fin 0 ↦ x (i.natAdd n)) = Fin.elim0 := by exact Subsingleton.elim _ _
  rw [he]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
