import PE.ExpLUT.Practical.PackedRing.Master
import PE.ExpLUT.Practical.FastWordChecks

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open FastWords PreimageSampling SpectralSampler BlockSampler FastTransform Source FinitePE
open Cslib.Probability

abbrev AnchorInt := Coordinate calendar → ℤ
def encodeAnchor (x : AnchorInt) := pack (p := calendar) (fun i => (x i:ZMod calendar.q))

def complete (T : Trap calendar) (x : AnchorInt) (v : Compact.R calendar)
    (S : Draws calendar) : AnchorInt := fun i =>
  x i + match i.1 with
  | .inl r => signedConvolution (trapInt T r) (liftedDigits v S) i.2
  | .inr j => liftedDigits v S j i.2

variable {I : Input calendar} {f : Factors} {w tape : List Bool}
    {x : AnchorInt} {v : Compact.R calendar} {S : Draws calendar} {s : Seeds calendarProfile}

def Rounded (I : Input calendar) (s : Seeds calendarProfile) (x : AnchorInt)
    (words : Coordinate calendar → List Bool) :=
  ∀ i, FiniteSampler.sample
    (actual.rounding (flatCenters 14 calendarBytes I calendarProfile s i)) (words i) = some (x i)

theorem round_bounds {words : Coordinate calendar → List Bool}
    (ha : Admitted calendarProfile I.T 21000) (hx : Rounded I s x words)
    (i : Coordinate calendar) : |x i| < 2^61 := by
  have h := hx i
  rw [calendar_centers I ha] at h
  apply (rounding_table (calendar_config I ha) s i calendar_geometry.initialized).draw_limit
  rw [← h]
  exact tape_retry _ 128 _

theorem complete_safe {words : Coordinate calendar → List Bool}
    (h : master f w = some I.T) (ha : Admitted calendarProfile I.T 21000)
    (hx : Rounded I s x words)
    (hs : (FiniteSampler.steps actual v (GPV.schedule calendar) ⟨0,0⟩).read tape = some S)
    (i : Coordinate calendar) : |complete I.T x v S i| < 2^63 := by
  have hb := lifted_range (tape_reached hs)
  obtain ⟨r,i⟩ := i
  cases r with
  | inl r => exact signed_add (master_bound h r) hb (round_bounds ha hx _) i
  | inr j =>
    change |x (.inr j,i) + liftedDigits v S j i| < 2^63
    exact (abs_add_le _ _).trans_lt (by have := round_bounds ha hx (.inr j,i);have := hb j i;omega)

theorem complete_eq {T : Trap calendar} (h : master f w = some T) (x : AnchorInt)
    (hs : (FiniteSampler.steps actual v (GPV.schedule calendar) ⟨0,0⟩).read tape = some S) :
    encodeAnchor (complete T x v S) =
      encodeAnchor x + stack T (finish calendar_algOK v S) := by
  apply Prod.ext
  · funext r i
    change ((x (.inl r,i) + signedConvolution (trapInt T r) (liftedDigits v S) i:ℤ):ZMod calendar.q)
      = (x (.inl r,i):ZMod calendar.q) + (stack T (finish calendar_algOK v S)).1 r i
    rw [Int.cast_add,← stack_tape h hs r]
    rfl
  · funext j i
    exact Int.cast_add _ _

theorem complete_preimage (I : Input calendar) (h : master f w = some I.T) (x : AnchorInt)
    (hs : (FiniteSampler.steps actual (syndrome I (encodeAnchor x))
      (GPV.schedule calendar) ⟨0,0⟩).read tape = some S) :
    row I (encodeAnchor (complete I.T x (syndrome I (encodeAnchor x)) S)) = I.u := by
  rw [complete_eq h x hs]
  exact preimage_eq I (G_finish calendar_algOK _ S)

theorem signed_anchor {x : AnchorInt} (hx : ∀ i, |x i| < 2^63)
    (r : Fin calendar.mBar ⊕ Fin calendar.tau) :
    Enc false (fun m => smallSigned m (fun i => x (r,i)))
      (fun i => (x (r,i):ZMod calendar.q)) := by
  intro m hm i
  have h := abs_lt.mp (hx (r,i))
  simp only [smallSigned,dite_eq_left i.isLt,Fin.eta]
  change Rep m _ (cast false hm (x (r,i):ZMod (modulus false)))
  rw [map_intCast]
  exact signed_rep (valid hm) ⟨h.1.le,h.2⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
