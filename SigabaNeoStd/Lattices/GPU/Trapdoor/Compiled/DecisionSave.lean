import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSaveResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd

/-!
# Saving the first undecided comparison
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Save
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

open Refill.Save (coinWrites wordWrites coinWrites_iff wordWrites_iff putCoin putWord
  request_heap request saveWrites final saved_sum saved_bound)

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data} {a : Request}
  {x y i acc : ℕ} {s : Thread} {l : Loc}

/-- The external inputs read by this path. -/
def inputs (coins : Buffer) : WriteSet := fun l => argsOnly l ∨ ∃ i < 3, coins.field 8 i l

/-- The first decision always saves the coin along with the sum and the bound. -/
def stores (base w : ℕ) (work : Buffer) : List WriteSet :=
  coinWrites base w work ++ wordWrites base w work

theorem stores_eq (base w : ℕ) (work : Buffer) :
    written (stores base w work) = saveWrites base w work 0 := by
  funext l
  apply propext
  simp only [stores,saveWrites,true_and,← coinWrites_iff,← wordWrites_iff,written_iff,
    List.mem_append]
  constructor
  · rintro ⟨a,h|h,r⟩
    · exact .inl ⟨a,h,r⟩
    · exact .inr ⟨a,h,r⟩
  · rintro (⟨a,h,r⟩|⟨a,h,r⟩)
    · exact ⟨a,.inl h,r⟩
    · exact ⟨a,.inr h,r⟩

theorem writes_free (hd : coins.slot ≠ work.slot) (hl : written (stores base w work) l) :
    ¬inputs coins l := by
  rw [stores_eq] at hl
  obtain ⟨_,rfl⟩ := Refill.Save.saveWrites_heap hl
  rintro (k|⟨_,_,_,_,k⟩)
  · exact k
  · exact hd (Loc.heap.inj k).1.symm

theorem getCoin (h : Prepared base w key draw work coins heap f a) (hi : i < 3) :
    Load ((machine base w key draw work coins heap).env threadZero) (inputs coins)
      (start base w key draw work coins heap f) (.sp .global) 8
      (addPtr coins.addr (8*i)).toNat (u (a.word i)).toNat :=
  DecisionFirst.readCoin h hi (fun _ k => .inr ⟨i,hi,k⟩)

/-- A tied leader runs instructions 974 to 1002 and reaches the exit at 1003 having
written the coin, the sum and the bound. -/
theorem saveRun (h : Prepared base w key draw work coins heap f a)
    (hcoins : Load ((machine base w key draw work coins heap).env threadZero) argsOnly
      (start base w key draw work coins heap f) (.sp .param) 8 1048576 (u coins.addr).toNat)
    (hwork : Load ((machine base w key draw work coins heap).env threadZero) argsOnly
      (start base w key draw work coins heap f) (.sp .param) 8 786432 (u work.addr).toNat)
    (hs : Abs s 974 (added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero (inputs coins)
        (start base w key draw work coins heap f) (final base w work a (acc/2^64) y (u (Fixed.word acc 0))
          (u (Fixed.word acc 1)) (u (Fixed.word acc 10))) s z (saveWrites base w work 0) ∧
      Abs z 1003 [] := by
  have hc : ((machine base w key draw work coins heap).env threadZero).code =
      (kernel base w).body := rfl
  have hw : ((machine base w key draw work coins heap).env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      (kernel base w) threadZero
  have wide : ∀ l, argsOnly l → inputs coins l := fun _ k => .inl k
  have first : Load ((machine base w key draw work coins heap).env threadZero) (inputs coins)
      (start base w key draw work coins heap f) (.sp .global) 8 (u coins.addr).toNat
      (u (a.word 0)).toNat := by
    have r := getCoin h (i := 0) (by decide)
    rw [addPtr,show u (8*0) = (0:UInt64) from rfl,UInt64.add_zero] at r
    exact r
  have sum (i : ℕ) (hi : i < 11) :=
    putWord h.target h.admit rfl threadZero (i := i) (a := a) (by omega)
      ((word_small acc i).trans (saved_sum acc y hi).symm)
  have bound (i : ℕ) (hi : i < 8) :=
    putWord h.target h.admit rfl threadZero (i := 11+i) (a := a) (by omega)
      ((word_small y i).trans (saved_bound acc y hi).symm)
  rw [← stores_eq]
  exact Block.block (P := machine base w key draw work coins heap) (t := threadZero)
    (R := inputs coins) (M := start base w key draw work coins heap f)
    (N := final base w work a (acc/2^64) y (u (Fixed.word acc 0))
          (u (Fixed.word acc 1)) (u (Fixed.word acc 10))) hs hc hw 29
    [u coins.addr,u work.addr,u (a.word 0),u (a.word 1),u (a.word 2)] (stores base w work) [] rfl
    (fun _ k => writes_free h.distinct k)
    ⟨hcoins.transport wide (fun _ _ => rfl),hwork.transport wide (fun _ _ => rfl),
      first,putCoin h.target h.admit rfl threadZero (i := 0) (by decide),
      getCoin h (i := 1) (by decide),putCoin h.target h.admit rfl threadZero (i := 1) (by decide),
      getCoin h (i := 2) (by decide),putCoin h.target h.admit rfl threadZero (i := 2) (by decide),
      sum 0 (by decide),sum 1 (by decide),sum 2 (by decide),sum 3 (by decide),
      sum 4 (by decide),sum 5 (by decide),sum 6 (by decide),sum 7 (by decide),
      sum 8 (by decide),sum 9 (by decide),sum 10 (by decide),
      bound 0 (by decide),bound 1 (by decide),bound 2 (by decide),bound 3 (by decide),
      bound 4 (by decide),bound 5 (by decide),bound 6 (by decide),bound 7 (by decide),trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Save
