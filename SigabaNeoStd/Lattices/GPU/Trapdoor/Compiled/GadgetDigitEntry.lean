import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext

/-!
# A full digit center and the capacity guard

The floor is corrected before the cursor test. An exhausted tape
therefore takes the branch to the failed digit with both the returned
value and its success flag still zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine)
open Distance (Trace)
open Distance.Trace (block enter)
open DigitHint (result)
open LiftFix (Yields)
open Read (attempts)
open SigabaNeo.Lattices.GPU.Trapdoor Geometric

variable {p : Params} {t : Id p} {s : Thread} {k i : ℕ} {x : ℤ}
    {R : WriteSet} {M N : Mem}

private def endBit (k : ℕ) := if k < attempts then 0 else 1

private theorem compare (hk : k+1 < 2^32) :
    Yields (block 2663 2) [(193,k)] [(2385,endBit k)] := by
  have h : (AluOp.setp .gt 32 false).apply [(AluOp.add 32).apply [k,1],896] = endBit k := by
    change (if Cmp.on .gt 32 false ((k+1) % 2^32) 896 then 1 else 0) =
      if k < 896 then 0 else 1
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split_ifs <;> omega
  exact ⟨_,rfl,congrArg some h,trivial⟩

private def tests (r : ℕ) : Bool := r == 2384 || r == 2385

private theorem capacity (hk : k+1 < 2^32) (hs : Abs s 2663 (result i x (loop t (i+1) x k))) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (if k < attempts then 2666 else 4961) (result i x (loop t (i+1) x k)) := by
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(193,k)]) tests hs ⟨by omega,trivial⟩ ⟨rfl,trivial⟩
  have b := a.more (Entry.code t) 2 rfl (compare hk)
  have c : Trace (machine p) t R M N tests s (if k < attempts then 2666 else 4961) [] := by
    split
    · rename_i e
      exact (b.fall (Entry.code t) (p := 2385) (dest := 4961) rfl
        (by rw [endBit,ite_eq_left e]; rfl)).keep trivial
    · rename_i e
      exact (b.jump (Entry.code t) (p := 2385) (dest := 4961) rfl
        (by rw [endBit,ite_eq_right e]; rfl)).keep trivial
  exact c.leave trivial hs (by
    simp [DigitHint.converted,DigitHint.pieces,DigitConvert.product,
      Distance.Trace.push,loop,saved,Reciprocal.carried,fixed,destination,Entry.initial,tests])

theorem start (hi : i < 30) (hx : Column.Bounded (i+1) x) (hk : k+1 < 2^32)
    (hs : Abs s 2510 (loop t (i+1) x k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      (if k < attempts then Abs z 2679 (digit t i x k) else Abs z 4961 (missing t)) := by
  obtain ⟨a,first,ha⟩ := DigitHint.floor (R := R) (M := M) (N := N) (Entry.code t) hi hx
    loop_regs ⟨rfl,rfl,rfl,rfl,trivial⟩ hs
  obtain ⟨b,guard,hb⟩ := capacity (R := R) (M := M) (N := N) hk ha
  by_cases e : k < attempts
  · rw [ite_eq_left e] at hb
    have ready : Live (result i x (loop t (i+1) x k))
        (Reciprocal.factors (normAt 2 (i+1)) (normAt 2 i) (retained t i x k)) :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have v := (Trial.digit_matches i hi x hx).toValid
    obtain ⟨z,last,hz⟩ := Reciprocal.digit (R := R) (M := M) (N := N)
      (Entry.code t) Reciprocal.digit_code (Entry.window t)
      (a := normAt 2 (i+1)) (b := normAt 2 i) v.first v.second
      (fun _ hm => .inl (retained_regs _ hm)) (hb.sub ready.sub)
    exact ⟨z,first.before (guard.before last),by rw [ite_eq_left e]; exact hz⟩
  rw [ite_eq_right e] at hb
  have no : Live (result i x (loop t (i+1) x k)) (missing t) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨b,first.before guard,by rw [ite_eq_right e]; exact hb.sub no.sub⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Context
