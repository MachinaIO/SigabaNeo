import SigabaNeoStd.GPU.PTX.Block.Complete

/-! # Combining live operands with the caller's preserved registers -/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {s v z : Thread} {b pc : ℕ} {rs xs : Bindings}

theorem Live.holds (h : Live s v) (hv : Scalar.holds v rs) : Scalar.holds s rs := by
  induction rs with
  | nil => trivial
  | cons p _ ih => exact ⟨h.reg _ _ hv.1,ih hv.2⟩

theorem Kept.holds (h : Kept b s z) (low : rs.all (fun i => i.1 < b) = true)
    (hs : Scalar.holds s rs) : Scalar.holds z rs := by
  induction rs with
  | nil => trivial
  | cons p _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at low
    exact ⟨h _ (of_decide_eq_true low.1) _ hs.1,ih low.2 hs.2⟩

theorem holds.append (f : Scalar.holds s rs) (g : Scalar.holds s xs) :
    Scalar.holds s (rs ++ xs) := by
  induction rs with
  | nil => exact g
  | cons _ _ ih => exact ⟨f.1,ih f.2⟩

theorem Live.attach (h : Live s (point pc rs)) (a : Scalar.holds (point pc rs) rs)
    (keep : Scalar.holds s xs) : Live s (point pc (rs ++ xs)) :=
  (Live.refl h.safe).cut h.pc ((h.holds a).append keep)

theorem Live.save (h : Live s v) (k : Kept b s z)
    (low : rs.all (fun i => i.1 < b) = true) (hv : Scalar.holds v rs) :
    Scalar.holds z rs := k.holds low (h.holds hv)

end PtxSym.Block.Scalar
