import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound

/-!
# The memory after one iteration of the quotient loop

`next f u x q M` is the memory `M` with the numerator `x` and the quotient `q`
in the frame of thread `u`. An iteration of the quotient loop runs from any
memory that holds the denominator and the quotient to this memory, and the two
differ exactly on the bytes that the iteration writes. Successive iterations
compose with `Round.chain`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Scalar.Depot

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Scalar.Depot.Frame} {u : Lanes lanes gx gy gz} {c : Shift.Site} {C : List PInstr}
  {R : Loc → Prop} {M : Mem} {l : Loc} {i d x q p : ℕ}

open Classical in
/-- The memory `M` with the numerator `x` and the quotient `q` in the frame of thread `u`. -/
noncomputable def next (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x q : ℕ) (M : Mem) :
    Mem := fun l =>
  if region f u numWord 8 l then image f numWord 8 (fun _ _ => x) M l
  else if region f u quoWord 8 l then image f quoWord 8 (fun _ _ => q) M l
  else M l

theorem next_num (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x q : ℕ) (M : Mem) :
    Holds f u numWord 8 x (next f u x q M) :=
  (holds f u numWord 8 (fun _ _ => x) M).same fun _ hl => ite_eq_left hl

theorem next_quo (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x q : ℕ) (M : Mem) :
    Holds f u quoWord 8 q (next f u x q M) :=
  (holds f u quoWord 8 (fun _ _ => q) M).same fun _ hl =>
    (ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl).trans (ite_eq_left hl)

/-- Outside the numerator and the quotient of thread `u` nothing changes. -/
theorem next_other (hn : ¬region f u numWord 8 l) (hq : ¬region f u quoWord 8 l) :
    next f u x q M l = M l :=
  (ite_eq_right hn).trans (ite_eq_right hq)

/-- The denominator, the threshold and the coin survive. -/
theorem next_keep {a n v : ℕ} (h : Holds f u a n v M)
    (far : (numWord+8 ≤ a ∧ a+n ≤ quoWord) ∨ cutWord ≤ a) :
    Holds f u a n v (next f u x q M) := by
  unfold numWord quoWord cutWord at far
  exact h.same fun _ hl => next_other
    (fun e => e.apart (t := u) (by unfold numWord; omega) hl)
    (fun e => e.apart (t := u) (by unfold quoWord; omega) hl)

/-- Outside the numerator, only the quotient words that change are different. -/
theorem next_frame (quotient : Holds f u quoWord 8 p M) (hn : ¬region f u numWord 8 l)
    (hw : ∀ j < 8, Fixed.word q j ≠ Fixed.word p j → ¬field f u (quoWord+j) l) :
    next f u x q M l = M l := by
  by_cases hq : region f u quoWord 8 l
  · obtain ⟨j,hj,m,hm,rfl⟩ := hq
    by_cases e : Fixed.word q j = Fixed.word p j
    · rw [next_quo f u x q M j hj m hm,e]
      exact (quotient j hj m hm).symm
    · exact (hw j hj e ⟨m,hm,rfl⟩).elim
  · exact next_other hn hq

/-- The memory after an iteration differs from the memory before it exactly on
the bytes that the iteration writes. -/
theorem step_frame (hq : q % 2^(i+1) = 0) (quotient : Holds f u quoWord 8 q M)
    (hl : ¬written f u d i x l) : next f u (rem d x) (acc d i x q) M l = M l := by
  refine next_frame quotient (fun n => hl (.inl n)) fun j _ ne e => ?_
  by_cases h : d ≤ Fixed.shl 8 x
  · by_cases w : j = i/32
    · exact hl (.inr ⟨h,w ▸ e⟩)
    · exact ne (acc_word d x hq w)
  · exact ne (by rw [acc_keep h])

/-- One iteration of the quotient loop, from any memory that holds the
denominator `d` and the quotient `q` to the memory with the new remainder and
the new quotient. -/
theorem step {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256) (hq : q % 2^(i+1) = 0)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Holds f u quoWord 8 q M)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M
        (next f u (rem d x) (acc d i x q) M) s z (written f u d i x) ∧
      Done c s z i (rem d x) :=
  run_arrays code hf hc hi hd hq start denominator quotient (next_num f u _ _ M)
    (next_quo f u _ _ M) hR

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round
