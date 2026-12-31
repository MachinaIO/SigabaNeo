import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceWrite

/-!
# Full execution of advance_kernel through all eleven writes per lane
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

variable {work : Buffer} {heap : List Alloc} {f : Products}

private theorem through (h : Input work heap f) (t : Id) {j : ℕ} (hj : j < 11) :
    let P := machine work heap
    ∃ z, Lane P t (reads work) P.init (work.image 4 (values f.next)) (P.env t).start z
      (span work (index t) (j+1)) ∧ Abs z 106 (afterStore work f (index t) j) := by
  intro P
  let i := index t
  let M := work.image 4 (values f.next)
  have hi : i < 31744 := index_bound (by decide) t
  have enter : ∃ z, Lane P t (reads work) P.init M (P.env t).start z (span work i j) ∧
      Abs z 56 (atLoop work f i j) := by
    induction j with
    | zero => rw [span_zero];exact boot h t M
    | succ j ih =>
      obtain ⟨a,run,ha⟩ := ih (by omega)
      obtain ⟨b,read,hb⟩ := fetch h t M (by omega : j < 11) ha
      obtain ⟨c,out,hc⟩ := store h t (by omega : j < 11) hb
      have first := run.append (read.before out) (free hi (by omega))
      rw [← span_succ] at first
      have yes : again j ≠ 0 := by rw [again,ite_eq_right (by omega)];decide
      have code : (P.env t).code = advance_kernel.body := rfl
      obtain ⟨z,loop,hz⟩ := taken (P := P) (t := t) (R := reads work) (M := P.init) (N := M)
        (p := 100) (dest := 56) hc code rfl rfl yes
      exact ⟨z,first.after loop (free hi (by omega)),
        hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩
  obtain ⟨a,run,ha⟩ := enter
  obtain ⟨b,read,hb⟩ := fetch h t M hj ha
  obtain ⟨z,out,hz⟩ := store h t hj hb
  rw [span_succ]
  exact ⟨z,run.append (read.before out) (free hi (by omega)),hz⟩

private theorem lane (h : Input work heap f) (t : Id) :
    Done (machine work heap) t (reads work) (writes work) (work.image 4 (values f.next)) := by
  let P := machine work heap
  have code : (P.env t).code = advance_kernel.body := rfl
  obtain ⟨a,run,ha⟩ := through h t (by decide : 10 < 11)
  obtain ⟨z,exit,hz⟩ := fall (P := P) (t := t) (R := reads work) (M := P.init)
    (N := work.image 4 (values f.next)) (p := 100) (dest := 56) ha code rfl rfl
  exact done (run.after exit (free (index_bound (by decide) t) le_rfl)) hz code rfl
    (fun _ => Or.inl)

theorem execute (h : Input work heap f) :
    Completed (machine work heap) (writes work) (work.image 4 (values f.next)) :=
  complete (C := advance_kernel.body) (fun _ => rfl) (by decide)
    (fun (t : Id) => free (index_bound (by decide) t) le_rfl) unique (lane h)

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
