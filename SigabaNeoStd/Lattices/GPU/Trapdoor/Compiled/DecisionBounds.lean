import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMulRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval

/-!
# The contracted tail and upper endpoint of the first decision
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option exponentiation.threshold 352
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {T : Type} {P : Machine T} {t : T} {W : WriteSet} {M N : Mem} {s : Thread}
    {a b c d e : UInt64} {R x : ℕ}

theorem fits (hR : R ≤ 2^35) (hx : x < 2^230) : x * (2*R) < 2^266 :=
  Nat.mul_lt_mul_of_lt_of_le (c := 2^230) (d := 2^36) hx (by omega) (by decide)

theorem precise (R : ℕ) (h : x % 2^144 = 0) : x * (2*R) % 2^144 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) _)

theorem initialTail (R : ℕ) (h : x % 2^144 = 0) :
    tailWord x R 0 = x * (2*R) / 2^36 := by
  have := precise R h
  rw [tailWord,contract,ite_eq_left (by omega),Nat.add_zero]

theorem tailFits (hR : R ≤ 2^35) (hx : x < 2^230) (h : x % 2^144 = 0) :
    tailWord x R 0 < 2^230 := by
  rw [initialTail R h]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (fits hR hx)

theorem upper (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : x < 2^230) (h : x % 2^144 = 0)
    (hs : Abs s 310 (mulStart R x a b c d e)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z 493 (added x (tailWord x R 0) a b c d e) := by
  obtain ⟨y,l,hy⟩ := mulRun (W := W) (M := M) (N := N) hc hw hR hx hs
  obtain ⟨z,k,hz⟩ := round (R := W) (M := M) (N := N) hc hw (fits hR hx) (precise R h) hy
  have ha : Abs z 458 (addends x (x * (2*R) / 2^36) a b c d e) :=
    hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  obtain ⟨u,r,hu⟩ := addRun (R := W) (M := M) (N := N) hc hw ha
  rw [initialTail R h]
  exact ⟨u,l.before (k.before r),hu⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
