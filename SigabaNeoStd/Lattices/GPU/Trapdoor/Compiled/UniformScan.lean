import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform
import SigabaNeoStd.GPU.PTX.Block.Reported
import SigabaNeoStd.GPU.PTX.Block.Width

/-! # The two finite scans in the key sampler

Both loops advance a 32-bit counter and index a tape by a 64-bit pointer.
The first word below the cutoff ends a scan. A miss at the last word
takes the status update path, including on the last lane of a partial grid.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {p start trials j x y w ptr : ℕ} {tape : WordTape}

def stopCode (p : ℕ) :=
  AluOp.apply (.not 64) [remU 64 18446744073709551615 p]

def test (w x y : ℕ) := taken (bit (Cmp.lt.on w false x y))

theorem stopCode_eq (hp : 1 < p) (hi : p < 2^64) (odd : Odd p) :
    stopCode p = cutoff p := by
  have lt := (Nat.mod_lt (2^64-1) (by omega : 0 < p)).trans hi
  rw [stopCode,remU_eq (by decide) hi,cutoff_eq hp odd]
  exact congrArg ((2^64-1) - ·) (Nat.mod_eq_of_lt lt)

theorem test_eq (hx : x < 2^w) (hy : y < 2^w) : test w x y = decide (x < y) := by
  simp only [test,taken_bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_lt]

def wordAddress (ptr start j : ℕ) :=
  IntOp.ptr ptr ((start+extend j)%2^64) 3

theorem wordAddress_eq (hj : j < 2^32) (h : ptr+8*(start+j) < 2^64) :
    wordAddress ptr start j = ptr+8*(start+j) := by
  rw [wordAddress,extend_eq hj,Nat.mod_eq_of_lt (by omega)]
  exact ptr_eq h

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
  {target : Maximum.Word}

structure Scan (e : Env Reg Loc) (R : Loc → Prop) (M : Mem) (tape : WordTape)
    (ptr start trials p : ℕ) : Prop where
  pos : 0 < trials
  fits : trials < 2^32
  large : 1 < p
  word : p < 2^64
  odd : Odd p
  read : ∀ j < trials, Load e R M (.sp .global) 8 (wordAddress ptr start j) (tape (start+j)).val

theorem scan {fallback : ℕ} (ok : Scan (P.env t) R M tape ptr start trials p)
    (loop hit done : ℕ → Thread) (miss : Thread)
    (step : ∀ j < trials, Through P t R W M (loop j) M
      (if (tape (start+j)).val < cutoff p then hit (tape (start+j)).val else
        if j+1 < trials then loop (j+1) else miss))
    (success : ∀ x < 2^64, Through P t R W M (hit x) M (done (x%p)))
    (fail : Atomic P t target R W M miss M (done fallback) 1) :
    let z := sample tape p start trials
    Atomic P t target R W M (loop 0) M (done (z.getD fallback)) (flag z) := by
  suffices ∀ k j : ℕ, j+(k+1) = trials →
      let z := sample tape p (start+j) (k+1)
      Atomic P t target R W M (loop j) M (done (z.getD fallback)) (flag z) by
    have ht := ok.pos
    have eq := this (trials-1) 0 (by omega)
    rwa [Nat.sub_add_cancel ht,Nat.add_zero] at eq
  intro k
  induction k with
  | zero =>
    intro j eq
    have go := step j (by omega)
    dsimp only
    rw [sample_succ (by have := ok.large; omega)]
    by_cases h : (tape (start+j)).val < cutoff p
    · rw [ite_eq_left h] at go ⊢
      exact (go.chain (success _ (tape _).isLt)).atomic
    · rw [ite_eq_right h,ite_eq_right (by omega : ¬j+1 < trials)] at go
      rw [ite_eq_right h,sample_zero]
      exact go.before fail
  | succ k ih =>
    intro j eq
    have go := step j (by omega)
    dsimp only
    rw [sample_succ (by have := ok.large; omega)]
    by_cases h : (tape (start+j)).val < cutoff p
    · rw [ite_eq_left h] at go ⊢
      exact (go.chain (success _ (tape _).isLt)).atomic
    · rw [ite_eq_right h,ite_eq_left (by omega : j+1 < trials)] at go
      rw [ite_eq_right h,Nat.add_assoc start j 1]
      exact go.before (ih (j+1) (by omega))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
