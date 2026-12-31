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

open Recovery WorkLayout

namespace Advance

variable {base w : ℕ} {work : Buffer} {heap : List Alloc} {f : Products}

private theorem through (h : Input base w work heap f) (t : Id w) {j : ℕ} (hj : j < 11) :
    let P := machine base w work heap
    ∃ z, Lane P t (reads base w work) P.init (work.image 4 (values base w f.next)) (P.env t).start z
      (span base w work (index t) (j+1)) ∧ Abs z 106 (afterStore work f (index t) j) := by
  intro P
  let i := index t
  let M := work.image 4 (values base w f.next)
  have hi := WorkLayout.index_lt t
  have enter : ∃ z, Lane P t (reads base w work) P.init M (P.env t).start z (span base w work i j) ∧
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
      have code : (P.env t).code = (kernel base w).body := rfl
      obtain ⟨z,loop,hz⟩ := taken (P := P) (t := t) (R := reads base w work) (M := P.init) (N := M)
        (p := 100) (dest := 56) hc code rfl rfl yes
      exact ⟨z,first.after loop (free hi (by omega)),
        hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩
  obtain ⟨a,run,ha⟩ := enter
  obtain ⟨b,read,hb⟩ := fetch h t M hj ha
  obtain ⟨z,out,hz⟩ := store h t hj hb
  rw [span_succ]
  exact ⟨z,run.append (read.before out) (free hi (by omega)),hz⟩

private theorem lane (h : Input base w work heap f) (t : Id w) :
    Done (machine base w work heap) t (reads base w work) (writes base work) (work.image 4 (values base w f.next)) := by
  let P := machine base w work heap
  have code : (P.env t).code = (kernel base w).body := rfl
  obtain ⟨a,run,ha⟩ := through h t (by decide : 10 < 11)
  obtain ⟨z,exit,hz⟩ := fall (P := P) (t := t) (R := reads base w work) (M := P.init)
    (N := work.image 4 (values base w f.next)) (p := 100) (dest := 56) ha code rfl rfl
  exact done (run.after exit (free (WorkLayout.index_lt t) le_rfl)) hz code rfl
    (fun _ => Or.inl)

theorem execute (h : Input base w work heap f) :
    Completed (machine base w work heap) (writes base work) (work.image 4 (values base w f.next)) :=
  complete (C := (kernel base w).body) (fun _ => rfl) (by rfl)
    (fun (t : Id w) => free (WorkLayout.index_lt t) le_rfl) unique (lane h)

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
