import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Separate

/-! # Preservation of byte ranges across split grids -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- Contents of a subinterval, including any data not touched by the
current launch. -/
def Keeps (a : Span) (len : ℕ) (B C : Bank) :=
  ∀ j < len, C a.slot (a.start+j) = B a.slot (a.start+j)

variable {q : Fourier} {u : Buffers} {i r n len k b w v : ℕ} {a : Span}
  {B C D : Bank} {l : Loc} {M : Mem}

namespace Keeps

theorem refl (a : Span) (len : ℕ) (B : Bank) : Keeps a len B B := fun _ _ => rfl

theorem trans (h : Keeps a len B C) (g : Keeps a len C D) : Keeps a len B D :=
  fun j hj => (g j hj).trans (h j hj)

theorem word (h : Keeps a len B C) (x : Word.At (Bank.memory B) k b w v)
    (same : k = a.slot) (lo : a.start ≤ b) (hi : b+w ≤ a.start+len) :
    Word.At (Bank.memory C) k b w v := by
  refine ⟨x.1,fun j hj => ?_⟩
  rw [← x.2 j hj]
  have e := h (b+j-a.start) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at e
  simp only [Bank.memory,same,e]

theorem array {f : ℕ → ℕ} (h : Keeps a len B C) (x : ArrayAt (Bank.memory B) k b w n f)
    (same : k = a.slot) (lo : a.start ≤ b) (hi : b+w*n ≤ a.start+len) :
    ArrayAt (Bank.memory C) k b w n f := by
  intro j hj
  have := Nat.mul_le_mul_left w hj
  rw [Nat.mul_succ] at this
  exact h.word (x _ hj) same (by omega) (by omega)

theorem save (win : Window u a w len)
    (miss : ∀ l, inside a len l → M l = Bank.memory B l) : Keeps a len B (u.save M) := by
  intro j hj
  have := win.room
  exact u.kept win.slot (by omega) (miss _ ⟨j,hj,rfl⟩)

theorem scatter {edits : ℕ → List Word.Edit} (win : Window u a w len)
    (miss : ∀ i < n, ∀ l, inside a len l → ¬Word.touches (edits i) l) :
    Keeps a len B (u.save (Word.scatter (Bank.memory B) n edits)) :=
  save win fun l hl => Word.scatter_miss fun i hi => miss i hi l hl

theorem fold {α : Type} {f : Bank → α → Bank} {xs : List α}
    (h : ∀ x ∈ xs, ∀ b, Keeps a len b (f b x)) : Keeps a len B (xs.foldl f B) := by
  induction xs generalizing B with
  | nil => exact refl _ _ _
  | cons x xs ih =>
    exact (h x List.mem_cons_self B).trans (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end Keeps

theorem Fourier.Valid.keeps (h : q.Valid u) (B : Bank) (win : Window u a w len)
    (miss : ∀ z < q.count, apart (q.dst z) q.len a len) :
    Keeps a len B (q.apply u B) := by
  apply splitRows_preserves (Keeps.refl a len B)
  intro i r le pos cap b hb
  have p : q.Part u i r := ⟨h,le,pos,cap⟩
  refine hb.trans (Keeps.scatter win ?_)
  intro c hc l x y
  have lt : c < (q.plan u i r).count := by
    simpa only [Ntt.Plan.count,Fourier.plan,Fourier.limbs_length] using hc
  exact (miss _ (p.zlt ⟨c,lt⟩)).exclude
    (p.destination (B:=b) ⟨c,lt⟩ (Span.touches.mp y)) x

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
