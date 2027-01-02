import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.GPU.PTX.Memory

/-! # Uniqueness of an interleaved launch's observable reply -/

namespace PtxSym.Block
open SigabaNeo.Hardware Lachesis Lachesis.Exec

variable {T : Type} {P : Machine T} {n : ℕ} {x : State T}

/-- Both certificates follow every enabled step, so one can follow the same
schedule to compare their conclusions. They need only agree on observations. -/
private theorem common {q r : State T → Prop}
    (h : Total P n (fun y => Ended P y ∧ q y) x)
    (k : Total P n (fun y => Ended P y ∧ r y) x) : ∃ y, q y ∧ r y := by
  induction h with
  | done result =>
    cases k with
    | done other => exact ⟨_,result.2,other.2⟩
    | more enabled _ _ =>
      obtain ⟨a,y,step⟩ := enabled
      exact (result.1.stopped a y step).elim
  | more enabled _ _ ih =>
    obtain ⟨a,y,step⟩ := enabled
    cases k with
    | done other => exact (other.1.stopped a y step).elim
    | more _ _ go => exact ih a y step (go a y step)

private theorem readback_eq {sizes : Fin n → ℕ} {a b : Reply n}
    (h : Readback x sizes a.status a.views)
    (k : Readback x sizes b.status b.views) : a = b := by
  have hs : a.status = b.status := by
    apply UInt32.toNat_inj.mp
    apply eq_of_bits_eight (n := 4) a.status.toNat_lt b.status.toNat_lt
    exact fun j hj => Val.num.inj ((h.1 j hj).symm.trans (k.1 j hj))
  have hv : a.views = b.views := by
    funext i
    obtain ⟨sa,ha⟩ := h.2 i
    obtain ⟨sb,hb⟩ := k.2 i
    apply ByteArray.ext
    apply Array.ext (sa.trans sb.symm)
    intro j ja jb
    have hj : j < sizes i := lt_of_lt_of_eq ja sa
    have e := Val.num.inj ((ha j hj).symm.trans (hb j hj))
    simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem ja,
      Array.getElem?_eq_getElem jb,Option.getD_some] using UInt8.toNat_inj.mp e
  cases a
  cases b
  exact Reply.mk.injEq .. |>.mpr ⟨hs,hv⟩

theorem executes_eq {sizes : Fin n → ℕ} {a b : Reply n}
    (h : Executes P sizes a.status a.views)
    (k : Executes P sizes b.status b.views) : a = b := by
  obtain ⟨_,ha,hb⟩ := common h k
  exact readback_eq ha hb

end PtxSym.Block

namespace SigabaNeo.Hardware
open PTX

/-- The address-space bound supplies a common admissible placement. This
prevents an empty set of layouts from certifying two different replies. -/
theorem Call.interleaved_unique {a n : ℕ} {c : Call a n} {coins : ByteArray}
    {p : PtxProgram} {r s : Reply n} (fits : c.Fits coins.size)
    (h : c.Executes p coins r .interleaved)
    (k : c.Executes p coins s .interleaved) : r = s := by
  obtain ⟨L,hl⟩ := c.admissible fits
  obtain ⟨_,e,_,_,_,_,_,_,run⟩ := h
  obtain ⟨_,e',_,_,_,_,_,_,run'⟩ := k
  cases Option.some.inj e
  cases Option.some.inj e'
  exact PtxSym.Block.executes_eq
    (run L hl (fun _ => none) (fun _ _ => none)).2
    (run' L hl (fun _ => none) (fun _ _ => none)).2

end SigabaNeo.Hardware
