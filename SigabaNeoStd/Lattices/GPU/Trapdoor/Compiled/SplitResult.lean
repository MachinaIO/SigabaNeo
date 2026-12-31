import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitBegin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitProducts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitColumns

/-!
# Storing each block result and continuing with the next product
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp
open WorkLayout
open NormV (reads save Group args_read)
open Refill (liveAt)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {c : Group w} {t : NormV.Id w} {s : Thread}

def gathered (d : Data) (w : ℕ) (c : Group w) :=
  gatherFrame (atBlock d.low w c) (atBlock d.high w c) (c.val%(4*w))

def carried (d : Data) (base w : ℕ) (work : Buffer) (c : Group w) :=
  later (atBlock d.high w c) (resultPtr base w work c)

theorem crossProduct (d : Data) (w c i : ℕ) :
    d.terms w 1 c i = 2*atBlock d.low w c i*atBlock d.high w c i := by
  simp only [Data.terms, show ¬(1 : ℕ) = 0 by decide, ↓reduceIte]

theorem highProduct (d : Data) (w c i : ℕ) :
    d.terms w 2 c i = atBlock d.high w c i*atBlock d.high w c i := by
  simp only [Data.terms, show ¬(2 : ℕ) = 0 by decide,show ¬(2 : ℕ) = 1 by decide,↓reduceIte]

theorem small (a : NormV.Data) (w c i : ℕ) : |atBlock a w c i| < 2^63 := bound _ _

theorem toCross (h : Input base w draw work heap d) (ht : blockOf c t)
    (done : Pass.Reduced firstResult (d.terms w 0 c) (gathered d w c) t s) :
    let P := machine base w draw work heap
    let M := memory base w draw work heap d 0
    ∃ z, Lane P t (sources c) M M s z (destinations base w work 0 t) ∧
      Abs z crossInput.pc (liveAt crossInput (d.terms w 1 c t.2) (carried d base w work c) t.2) := by
  intro P M
  change t.1 = c at ht
  subst c
  obtain ⟨v,hs,hv⟩ := done
  have dev := layout base w draw work heap
  have arg := (paramWork h t).transport (S := sources t.1) (N := M) (fun _ a => .inr a)
    (preserved base w draw work heap d 0)
  obtain ⟨y,r,hy⟩ := address (P := P) (t := t) (N := M) (c := t.1)
    (dev.code t) (dev.window t) h.width t.2.isLt arg hs
  have mem := cells h t t.1 (j := 0) (by decide)
  simp only [Nat.mul_zero] at mem
  obtain ⟨a,q,ha⟩ := (saveLow (form base) base w (atBlock d.low w t.1)
    (atBlock d.high w t.1) (t.1.val%(4*w)) (resultPtr base w work t.1)).run
    (P := P) (t := t) (M := M) (dev.code t) (dev.window t) mem hy hv
  obtain ⟨z,k,hz⟩ := double (P := P) (t := t) (M := M) (N := M) (R := blank)
    (dev.code t) (dev.window t) ha (small d.low _ _ _) (small d.high _ _ _)
  refine ⟨z,r.before (Block.Spec.inputs (q.after k (fun _ _ e => e.elim)) (fun _ e => e.elim)),?_⟩
  rw [crossProduct]
  exact hz

theorem toHigh (h : Input base w draw work heap d) (ht : blockOf c t)
    (done : Pass.Reduced crossResult (d.terms w 1 c) (carried d base w work c) t s) :
    let P := machine base w draw work heap
    let M := memory base w draw work heap d 1
    ∃ z, Lane P t (sources c) M M s z (destinations base w work 1 t) ∧
      Abs z highInput.pc (liveAt highInput (d.terms w 2 c t.2) (carried d base w work c) t.2) := by
  intro P M
  change t.1 = c at ht
  subst c
  obtain ⟨v,hs,hv⟩ := done
  have dev := layout base w draw work heap
  have mem := cells h t t.1 (j := 1) (by decide)
  rw [show 16*(4*w*1) = 64*w by omega] at mem
  obtain ⟨a,q,ha⟩ := (saveCross (form base) base w (atBlock d.high w t.1)
    (resultPtr base w work t.1)).run (P := P) (t := t) (M := M)
    (dev.code t) (dev.window t) mem hs hv
  obtain ⟨z,k,hz⟩ := squareHigh (P := P) (t := t) (M := M) (N := M) (R := blank)
    (dev.code t) (dev.window t) ha (small d.high _ _ _)
  refine ⟨z,Block.Spec.inputs (q.after k (fun _ _ e => e.elim)) (fun _ e => e.elim),?_⟩
  rw [highProduct]
  exact hz

theorem halt (h : Input base w draw work heap d) (ht : blockOf c t)
    (done : Pass.Reduced highResult (d.terms w 2 c) (carried d base w work c) t s) :
    let P := machine base w draw work heap
    let M := memory base w draw work heap d 2
    ∃ z, Lane P t blank M M s z (leader (column base w work 2 c) t) ∧ finished P t z := by
  intro P M
  change t.1 = c at ht
  subst c
  obtain ⟨v,hs,hv⟩ := done
  have dev := layout base w draw work heap
  have mem := cells h t t.1 (j := 2) (by decide)
  rw [show 16*(4*w*2) = 128*w by omega] at mem
  obtain ⟨a,q,ha⟩ := (saveHigh (form base) base w (atBlock d.high w t.1)
    (resultPtr base w work t.1)).run (P := P) (t := t) (M := M)
    (dev.code t) (dev.window t) mem hs hv
  exact stop q ha (dev.code t) (by unfold kernel; cases form base <;> rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
