import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd

/-!
# The proposal status written by the first decision

Instructions 964 to 973 of `decision_first_kernel` translate the comparison
code in register 769 into `Proposal::status` and leave through instruction 1003
unless the code asks for a refinement. Instructions 611 to 616 report a retry
directly when the interval test already fails.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {x y : ℕ} {acc : ℕ}

theorem status_args (l : Loc) (k : draw.field 4 (WorkLayout.drawStatus w) l) : ¬argsOnly l :=
  Refill.Save.field_args l k

/-- Instructions 964 to 972 store the status and leave the branch flag in register 856. -/
theorem statusStore (h : Prepared base w key draw work coins heap f a) {code : ℕ} (hc : code ≤ 2)
    (hs : Abs s 964 ((769,u code)::added x y acc 1572864 1572896))
    (arg : Load ((machine base w key draw work coins heap).env threadZero) argsOnly
      (start base w key draw work coins heap f) (.sp .param) 8 524288 (u draw.addr).toNat) :
    ∃ b, Lane (machine base w key draw work coins heap) threadZero argsOnly
        (start base w key draw work coins heap f) (draw.image 4 fun _ => statusOf code) s b
        (written [draw.field 4 (WorkLayout.drawStatus w)]) ∧
      Abs b 973 ((856,if code = 2 then 0 else 1)::added x y acc 1572864 1572896) := by
  let P := machine base w key draw work coins heap
  have code_ : (P.env threadZero).code = (kernel base w).body := rfl
  have hw : (P.env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      (kernel base w) threadZero
  obtain rfl|rfl|rfl : code = 0 ∨ code = 1 ∨ code = 2 := by omega
  all_goals
    exact Block.block (P := P) (t := threadZero) (R := argsOnly)
      (M := start base w key draw work coins heap f) hs code_ hw 9 [u draw.addr]
      [draw.field 4 (WorkLayout.drawStatus w)] _ rfl (fun l k => k.elim (status_args l) fun b => b.elim)
      ⟨arg,Immediate.add h.drawFits rfl ⟨putStatus h.toInput threadZero _ (by decide),by live⟩⟩

/-- Instructions 964 to 973. Thread zero writes the status of the comparison code and
continues at instruction 974 only for a refinement. -/
theorem statusRun (h : Prepared base w key draw work coins heap f a) {code : ℕ} (hc : code ≤ 2)
    (hs : Abs s 964 ((769,u code)::added x y acc 1572864 1572896))
    (arg : Load ((machine base w key draw work coins heap).env threadZero) argsOnly
      (start base w key draw work coins heap f) (.sp .param) 8 524288 (u draw.addr).toNat) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero argsOnly
        (start base w key draw work coins heap f) (draw.image 4 fun _ => statusOf code) s z
        (draw.field 4 (WorkLayout.drawStatus w)) ∧
      Abs z (if code = 2 then 974 else 1003) (added x y acc 1572864 1572896) := by
  let P := machine base w key draw work coins heap
  have code_ : (P.env threadZero).code = (kernel base w).body := rfl
  obtain ⟨b,wr,hb⟩ := statusStore h hc hs arg
  simp only [written,blank,or_false] at wr
  by_cases last : code = 2
  · rw [ite_eq_left last] at hb ⊢
    obtain ⟨z,jump,hz⟩ := fall (P := P) (t := threadZero) (R := argsOnly)
      (M := start base w key draw work coins heap f) (N := draw.image 4 fun _ => statusOf code)
      hb code_ (dest := 1003) rfl rfl
    exact ⟨z,wr.after jump status_args,hz.tail rfl⟩
  · rw [ite_eq_right last] at hb ⊢
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := threadZero) (R := argsOnly)
      (M := start base w key draw work coins heap f) (N := draw.image 4 fun _ => statusOf code)
      (v := 1) hb code_ (dest := 1003) rfl rfl (by decide)
    exact ⟨z,wr.after jump status_args,hz.tail rfl⟩

/-- Instructions 611 to 616 report a failed interval test and branch to the exit. -/
theorem retryRun (h : Prepared base w key draw work coins heap f a)
    (hs : Abs s 611 []) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero argsOnly
        (start base w key draw work coins heap f) (draw.image 4 fun _ => statusOf 0) s z
        (draw.field 4 (WorkLayout.drawStatus w)) ∧ Abs z 1003 [] := by
  let P := machine base w key draw work coins heap
  have code_ : (P.env threadZero).code = (kernel base w).body := rfl
  have hw : (P.env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      (kernel base w) threadZero
  obtain ⟨b,wr,hb⟩ := Block.block (P := P) (t := threadZero) (R := argsOnly)
    (M := start base w key draw work coins heap f)
    (N := draw.image 4 fun _ => statusOf 0) hs code_ hw 5 [u draw.addr]
    [draw.field 4 (WorkLayout.drawStatus w)] [] rfl
    (fun l k => k.elim (status_args l) fun b => b.elim)
    ⟨paramAt h (i := 1) (by decide),Immediate.add h.drawFits rfl
      ⟨putStatus h.toInput threadZero 4 (by decide),trivial⟩⟩
  simp only [written,blank,or_false] at wr
  obtain ⟨z,jump,hz⟩ := branch (P := P) (t := threadZero) (R := argsOnly)
    (M := start base w key draw work coins heap f)
    (N := draw.image 4 fun _ => statusOf 0) hb code_ (dest := 1003) (g := none) rfl rfl
  exact ⟨z,wr.after jump status_args,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
