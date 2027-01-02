import SigabaNeoStd.GPU.PTX.Block.Numbers
import SigabaNeoStd.GPU.PTX.Block.Saved

/-! # Straight-line ALU blocks between register cuts -/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ σ : Bindings} {C : List PInstr} {pc k b : ℕ}

theorem readReg_eq (r : Reg) (ρ : Bindings) : readReg r ρ = Straight.find ρ r := by
  induction ρ with
  | nil => rfl
  | cons pair ρ ih =>
    obtain ⟨i,x⟩ := pair
    rw [readReg,Straight.find,ih]
    by_cases e : i = r
    · subst i; simp
    · rw [if_neg (Ne.symm e),show Nat.beq i r = false by
        cases v : Nat.beq i r
        · rfl
        · exact (e (Nat.eq_of_beq_eq_true v)).elim]
      rfl

theorem known_zero (h : Straight.Known s 0 ρ) : holds s ρ := by
  induction ρ with
  | nil => trivial
  | cons pair ρ ih =>
    obtain ⟨i,x⟩ := pair
    rw [Straight.Known,Nat.zero_add] at h
    exact ⟨h.1,ih h.2⟩

theorem numeric (hc : (P.env t).code = C)
    (ok : Straight.Checked (C.drop pc) k b ρ σ) :
    Preserves P t b R blank M N (point pc ρ) (point (pc+k) σ) := by
  intro s live
  have h : Straight.Tracks id 0 s ρ := by
    intro i v hv
    rw [Nat.zero_add]
    exact live.reg _ _ ((readReg_eq i ρ).trans hv)
  unfold Straight.Checked at ok
  split at ok
  next f eq =>
    have site : Straight.At 0 (C.drop pc) (P.env t).code s.pc k := by
      rw [hc,live.pc]
      exact Straight.localAt ..
    obtain ⟨z,go,hz,loc,out,keep⟩ :=
      Straight.scan_sound (M:=M) (N:=N) (R:=R) Straight.compute_sound h live.safe site eq
    refine ⟨z,go,(Live.refl hz).cut (loc.trans (congrArg (·+k) live.pc))
      (known_zero (Straight.tracks_known out ok)),?_⟩
    intro r hr x hx
    rw [keep _ (fun i hi => by rw [Nat.zero_add]; exact (hr.trans_le (of_decide_eq_true hi)).ne)]
    exact hx
  · contradiction

end PtxSym.Block.Scalar
