import SigabaNeoStd.Lattices.GPU.Runtime.IntegerState
import SigabaNeoStd.Lattices.GPU.Runtime.LongWord

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

open LongWord

/-! A cut through the output buffer. Words below the cut encode the first
integer and words above it encode the second. Both traversal directions
preserve the sign, scratch digits and read-only data. -/

structure Ready (v : Input) (P : Machine v.call.Id) (i : ℕ) (M : Mem) : Prop where
  saved : v.saved i v.s.limbs M
  source : Accesses P.init M (v.access i)

theorem Ready.update (u : Ready v P i M) (j x : ℕ) : Ready v P i (replace v M i j x) := by
  refine ⟨fun k hk => (u.saved k hk).agree ?_,u.source.put (k:=6) rfl _ _ _⟩
  rintro l ⟨_,_,rfl⟩
  refine Word.frame _ ?_
  rintro ⟨_,_,e⟩
  cases e

def Window (v : Input) (P : Machine v.call.Id) (i x y j : ℕ) (M : Mem) :=
  Ready v P i M ∧ sign v i M ∧
    ∀ k < v.words, contains v M i k (part (if k < j then x else y) k)

theorem lowEnd (ok : Ready v P i M) (old : words v M i y) (x : ℕ) :
    Window v P i x y 0 M :=
  ⟨ok,old.1,fun k h => by rw [ite_eq_right (Nat.not_lt_zero _)];exact old.2 k h⟩

theorem highEnd (ok : Ready v P i M) (old : words v M i x) (y : ℕ) :
    Window v P i x y v.words M :=
  ⟨ok,old.1,fun k h => by rw [ite_eq_left h];exact old.2 k h⟩

theorem Window.atLow (w : Window v P i x y 0 M) : words v M i y :=
  ⟨w.2.1,fun k h => by simpa only [Nat.not_lt_zero,ite_false] using w.2.2 k h⟩

theorem Window.atHigh (w : Window v P i x y v.words M) : words v M i x :=
  ⟨w.2.1,fun k h => by simpa only [h,ite_true] using w.2.2 k h⟩

theorem Window.above (w : Window v P i x y j M) (hj : j < v.words) :
    contains v M i j (part y j) := by
  simpa only [lt_self_iff_false,ite_false] using w.2.2 j hj

theorem Window.below (w : Window v P i x y (j+1) M) (hj : j < v.words) :
    contains v M i j (part x j) := by
  simpa only [Nat.lt_succ_self,ite_true] using w.2.2 j hj

theorem Window.up (w : Window v P i x y j M) :
    Window v P i x y (j+1) (replace v M i j (part x j)) := by
  refine ⟨w.1.update ..,keptSign w.2.1 ..,?_⟩
  intro k hk
  by_cases e : k = j
  · subst k;rw [ite_eq_left (Nat.lt_succ_self _)];exact setWord _ _ _ _ (fits ..)
  · have q : (k < j+1) = (k < j) := propext (by omega)
    simp only [q];exact keptWord (w.2.2 k hk) e _

theorem Window.down (w : Window v P i x y (j+1) M) :
    Window v P i x y j (replace v M i j (part y j)) := by
  refine ⟨w.1.update ..,keptSign w.2.1 ..,?_⟩
  intro k hk
  by_cases e : k = j
  · subst k;rw [ite_eq_right (lt_irrefl _)];exact setWord _ _ _ _ (fits ..)
  · have q : (k < j) = (k < j+1) := propext (by omega)
    simp only [q];exact keptWord (w.2.2 k hk) e _

theorem read (h : Valid v) (d : Device v.call P L code) (t : v.call.Id)
    (hi : i < v.work) (hj : j < v.words) (atWord : contains v M i j x)
    (eq : a = IntOp.ptr (L.outAddrs 0) (word v i j) 3) :
    Load (P.env t) (v.access i) M (.sp .global) 8 a x :=
  Storage.readWord (d.io t) rfl (h.idx hi hj)
    (fun l w => .inr (ownOut h hi hj l w)) atWord eq

theorem write (h : Valid v) (d : Device v.call P L code) (t : v.call.Id)
    (hi : i < v.work) (hj : j < v.words) (M : Mem)
    (eq : a = IntOp.ptr (L.outAddrs 0) (word v i j) 3) (e : x = y) :
    Written (v.own i) M (replace v M i j y)
      (Store (P.env t) (replace v M i j y) (.sp .global) 8 a x) :=
  Storage.writeWord (d.io t) rfl (h.idx hi hj) (ownOut h hi hj) M eq e

theorem outStart (h : Valid v) (hi : i < v.work) : plus (v.out i) 1 = v.out i+1 :=
  inc ((h.idx hi h.words).trans (h.bound.trans (by decide)))

theorem fromStart (v : Input) (L : PtxHeapLayout v.arity 1) (i j : ℕ) :
    offset (plus (v.ptr L i) (scaled j 3)) 0 = IntOp.ptr (L.outAddrs 0) (word v i j) 3 := by
  rw [shifted,Regs.ptr_eq,Regs.ptr_eq]
  simp only [Input.ptr,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,
    Nat.mod_add_mod,Nat.add_mod_mod,word]
  congr 1;ring

theorem fromOffset (v : Input) (L : PtxHeapLayout v.arity 1) (i j : ℕ) :
    offset (plus (L.outAddrs 0) (scaled (plus j (v.out i+1)) 3)) 0 =
      IntOp.ptr (L.outAddrs 0) (word v i j) 3 := by
  rw [shifted,Regs.ptr_eq,Regs.ptr_eq,plus_eq,base,← Nat.add_mod_mod (L.outAddrs 0),
    Nat.mod_mul_mod,Nat.add_mod_mod,word]
  congr 1;ring


end SigabaNeo.Lattices.GPU.Runtime.Integers
