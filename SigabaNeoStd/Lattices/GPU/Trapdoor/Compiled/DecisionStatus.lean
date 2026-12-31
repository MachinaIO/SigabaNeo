import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd

/-!
# The proposal status written by the first decision

Instructions 661 to 670 of `decision_first_kernel` translate the comparison
code in register 495 into `Proposal::status` and leave through instruction 700
unless the code asks for a refinement. Instructions 306 to 308 report a retry
directly when the interval test already fails.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {x y : ℕ} {p q e : UInt64}

/-- The status for a comparison code: 1 accepts, 0 retries and 2 refines. -/
def statusOf : ℕ → ℕ
  | 1 => 0
  | 0 => 4
  | _ => 5

theorem status_args (l : Loc) (k : draw.field 4 drawStatus l) : ¬argsOnly l := by
  obtain ⟨_,_,rfl⟩ := k
  exact id

/-- The branch flag in register 582 does not hide any register of the sum. -/
theorem pastFlag (w : UInt64) (r : ℕ) (v : UInt64)
    (k : look (added x y p q e 1572864 1572896) r = some v) :
    look ((582,w)::added x y p q e 1572864 1572896) r = some v := by
  have live : Live ((582,w)::added x y p q e 1572864 1572896)
      (added x y p q e 1572864 1572896) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,trivial⟩
  exact live.sub r v k

/-- Instructions 661 to 669 store the status and leave the branch flag in register 582. -/
theorem statusStore (h : Prepared key draw work coins heap f a) {code : ℕ} (hc : code ≤ 2)
    (hs : Abs s 661 ((495,u code)::added x y p q e 1572864 1572896))
    (arg : Load ((machine key draw work coins heap).env threadZero) argsOnly
      (start key draw work coins heap f) (.sp .param) 8 524288 (u draw.addr).toNat) :
    ∃ b, Lane (machine key draw work coins heap) threadZero argsOnly
        (start key draw work coins heap f) (draw.image 4 fun _ => statusOf code) s b
        (written [draw.field 4 drawStatus]) ∧
      Abs b 670 ((582,if code = 2 then 0 else 1)::added x y p q e 1572864 1572896) := by
  let P := machine key draw work coins heap
  have code_ : (P.env threadZero).code = decision_first_kernel.body := rfl
  have hw : (P.env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      decision_first_kernel threadZero
  obtain rfl|rfl|rfl : code = 0 ∨ code = 1 ∨ code = 2 := by omega
  all_goals
    exact Block.block (P := P) (t := threadZero) (R := argsOnly)
      (M := start key draw work coins heap f) hs code_ hw 9 [u draw.addr]
      [draw.field 4 drawStatus] _ rfl (fun l k => k.elim (status_args l) fun b => b.elim)
      ⟨arg,putStatus h.toInput threadZero _ (by decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Instructions 661 to 670. Thread zero writes the status of the comparison code and
continues at instruction 671 only for a refinement. -/
theorem statusRun (h : Prepared key draw work coins heap f a) {code : ℕ} (hc : code ≤ 2)
    (hs : Abs s 661 ((495,u code)::added x y p q e 1572864 1572896))
    (arg : Load ((machine key draw work coins heap).env threadZero) argsOnly
      (start key draw work coins heap f) (.sp .param) 8 524288 (u draw.addr).toNat) :
    ∃ z, Lane (machine key draw work coins heap) threadZero argsOnly
        (start key draw work coins heap f) (draw.image 4 fun _ => statusOf code) s z
        (draw.field 4 drawStatus) ∧
      Abs z (if code = 2 then 671 else 700) (added x y p q e 1572864 1572896) := by
  let P := machine key draw work coins heap
  have code_ : (P.env threadZero).code = decision_first_kernel.body := rfl
  obtain ⟨b,wr,hb⟩ := statusStore h hc hs arg
  simp only [written,blank,or_false] at wr
  by_cases last : code = 2
  · rw [ite_eq_left last] at hb ⊢
    obtain ⟨z,jump,hz⟩ := fall (P := P) (t := threadZero) (R := argsOnly)
      (M := start key draw work coins heap f) (N := draw.image 4 fun _ => statusOf code)
      hb code_ (dest := 700) rfl rfl
    exact ⟨z,wr.after jump status_args,hz.sub (pastFlag 0)⟩
  · rw [ite_eq_right last] at hb ⊢
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := threadZero) (R := argsOnly)
      (M := start key draw work coins heap f) (N := draw.image 4 fun _ => statusOf code)
      (v := 1) hb code_ (dest := 700) rfl rfl (by decide)
    exact ⟨z,wr.after jump status_args,hz.sub (pastFlag 1)⟩

/-- Instructions 306 to 308. A failed interval test stores the retry status without
reading memory and leaves through instruction 700. -/
theorem retryRun (h : Prepared key draw work coins heap f a) (M : Mem)
    (hs : Abs s 306 [(14,u draw.addr + 1880064)]) :
    ∃ z, Lane (machine key draw work coins heap) threadZero blank M
        (draw.image 4 fun _ => statusOf 0) s z (draw.field 4 drawStatus) ∧
      Abs z 700 [(14,u draw.addr + 1880064)] := by
  let P := machine key draw work coins heap
  have code_ : (P.env threadZero).code = decision_first_kernel.body := rfl
  have hw : (P.env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      decision_first_kernel threadZero
  obtain ⟨b,wr,hb⟩ := Block.block (P := P) (t := threadZero) (R := blank) (M := M)
    (N := draw.image 4 fun _ => statusOf 0) hs code_ hw 2 [] [draw.field 4 drawStatus]
    [(14,u draw.addr + 1880064)] rfl (fun _ _ k => k.elim)
    ⟨putStatus h.toInput threadZero 4 (by decide),rfl,trivial⟩
  simp only [written,blank,or_false] at wr
  obtain ⟨z,jump,hz⟩ := branch (P := P) (t := threadZero) (R := blank) (M := M)
    (N := draw.image 4 fun _ => statusOf 0) hb code_ (dest := 700) (g := none) rfl rfl
  exact ⟨z,wr.after jump (fun _ _ k => k.elim),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
