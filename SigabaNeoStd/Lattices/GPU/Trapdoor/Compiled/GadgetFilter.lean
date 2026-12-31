import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilter

/-!
# A filter site of gadget_kernel

A site reads zero from its outcome register, the bucket `b`, the 26-bit coin prefix and
the two endpoint words `l` and `h`. A lane runs the site without a store and reaches the
vote after it. The outcome register then holds the outcome of `Double.PTX.test l h b`:
0 to reject, 1 to accept and 2 to request the exact comparison. The register `base+86`
holds the predicate of the vote, which is 1 exactly when the outcome is not 0. Every
register besides the outcome register and the 87 registers from `base` keeps the value
that the lane held before.

The two guard paths hold for all endpoint words. The path through the binary64
arithmetic requires `White.Filter.Arith`, because a lane step cannot choose the bits of
an unspecified NaN.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Filter (scaledAt Arith code_lt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {b l h : ℕ}

/-- The seven guards and the first 86 instructions from `main` leave the outcome of
`Double.PTX.test` in the outcome register: 0 for `some false`, 1 for `some true` and 2
for `none`. -/
theorem test_run (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (hb : b < 2^32)
    (q : PrefixBits) (f : ¬(b = 16 ∨ ge64 l = 1) → lt64 h ≠ 0 → Arith l h b)
    (hs : Abs s c.pc ρ) (live : Live ρ (c.inputs l h b q.val)) :
    Runs P t R M N c s ρ c.exit (c.voted (code (test l h b q))) := by
  have hp : q.val < 2^32 := q.isLt.trans (by decide)
  rw [White.Filter.test_eq]
  by_cases g : b = 16 ∨ ge64 l = 1
  · rw [ite_eq_left g]
    exact reject K F hc hw hl hb g hs live
  rw [ite_eq_right g]
  have r := enter (R := R) (M := M) (N := N) K F hc hw hl hb g hs live
  by_cases w : lt64 h = 0
  · rw [ite_eq_left w,show code (if q.val = 0 then none else some false) =
      if q.val = 0 then 2 else 0 by split <;> rfl]
    exact r.next fun _ _ hy lv => wide K F hc hw hh hp w hy lv
  rw [ite_eq_right w]
  have w1 : lt64 h = 1 := by
    by_contra k
    exact w (fsetp_bit _ _ _ k)
  have fin := f g w
  have r := r.next fun _ _ hy lv => narrow K F hc hw hh w1 hy lv
  have r := r.next fun _ _ hy lv => taylor K F hc hw hl hh fin.fin hy lv
  have r := r.next fun _ _ hy lv => upper K F hc hw hb hp fin hy lv
  by_cases cmp : PTX.le (scaledAt b (sq l h 14).2) (cvt 32 q.val) = 1
  · rw [ite_eq_left cmp]
    rw [cmp] at r
    exact r.next fun _ _ hy lv => below K F hc hy lv
  have zero : PTX.le (scaledAt b (sq l h 14).2) (cvt 32 q.val) = 0 := fsetp_bit _ _ _ cmp
  rw [ite_eq_right cmp,show code (if PTX.gt (scaledAt b (sq l h 14).1)
    (cvt 32 (next q.val)) = 1 then some true else none) =
      if PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next q.val)) = 1 then 1 else 2 by
        split <;> rfl]
  rw [zero] at r
  have r := r.next fun _ _ hy lv => lower K F hc hw hp fin hy lv
  have bit : PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next q.val)) = 0 ∨
      PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next q.val)) = 1 := by
    by_cases e : PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next q.val)) = 1
    · exact Or.inr e
    · exact Or.inl (fsetp_bit _ _ _ e)
  exact r.next fun _ _ hy lv => select K F hc hw bit hy lv

/-- The predicate of the vote is 0 exactly when the filter rejects. -/
theorem code_vote (o : Option Bool) :
    (if code o = 0 then 0 else 1) = if o = some false then 0 else 1 := by
  rcases o with _ | _ | _ <;> rfl

/-- A lane runs a filter site without a store. From zero in the outcome register, the
bucket `b`, the coin prefix and the endpoint words `l` and `h` it reaches the vote after
the site with the outcome of `Double.PTX.test l h b` in the outcome register and the
predicate "the outcome is not zero" in the register `base+86`. -/
theorem run (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (hb : b < 2^32)
    (q : PrefixBits) (f : ¬(b = 16 ∨ ge64 l = 1) → lt64 h ≠ 0 → Arith l h b)
    (hs : Abs s c.pc ρ) (live : Live ρ (c.inputs l h b q.val)) :
    Runs P t R M N c s ρ c.next (c.outcome (code (test l h b q))) :=
  (test_run K F hc hw hl hh hb q f hs live).next fun _ _ hy lv =>
    ballot K F hc hw (code_lt _) hy lv

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
