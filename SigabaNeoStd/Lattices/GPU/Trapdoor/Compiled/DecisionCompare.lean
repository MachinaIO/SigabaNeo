import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionExecute
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Accept

/-!
# Agreement with the first interval comparison of the acceptance circuit
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context Word U64)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

set_option exponentiation.threshold 1024

noncomputable section

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}
    {p : Generated.Coordinates w} {f : Data} {a : Request}

/-- The threshold test in `acceptTest`, the first tail register and
the two-bit decision in `decideRound`. The two-bit output is observed
only when the threshold test passes. -/
def Compared (b : ℕ) (f : Data) (a : Request) (r : C.Input) (v : Word C 352) (d : U64 C)
    (coin : Word C 192) : Prop :=
  let cost := Gates.costWord b v
  let warm := Gates.shrink cost (d.add d)
  let proceed := cost.lt (.constant 256 (64 * 2^224))
  (cost.bits r).toNat = initialWord b (f.total b) ∧
  (warm.bits r).toNat = f.tail b a ∧
  proceed.test r = decide (initialWord b (f.total b) < 2^230) ∧
  (if proceed.test r then
      (Gates.compareInterval 0 false (Gates.lower cost) (Gates.upperBound cost warm) coin).bits r
    else 0) = Gates.Binary.code (f.answer b a)

theorem quick_eq (b : Decision.Bounds) (c : ComparisonCoin) :
    Gates.decisionAt 0 false b c = Double.PTX.quick b (highBits c) := by
  unfold Gates.decisionAt
  cases Double.PTX.quick b (highBits c) <;> rfl

theorem compared {v : Word C 352} {d : U64 C} {coin : Word C 192}
    (hrow : a.row ≤ 2^35) (hc : ((Gates.costWord b v).bits r).toNat = initialWord b (f.total b))
    (hd : (d.bits r).toNat = a.row) (ha : (coin.bits r).toNat = a.coin.val) :
    Compared b f a r v d coin := by
  have h2 : ((d.add d).bits r).toNat = 2*a.row := by
    rw [Word.bits_add,BitVec.toNat_add,hd,two_mul,Nat.mod_eq_of_lt (by omega)]
  have ht : ((Gates.shrink (Gates.costWord b v) (d.add d)).bits r).toNat = f.tail b a :=
    Gates.shrink_eq hc h2 (by omega)
  have cond : ((Gates.costWord b v).lt (.constant 256 (64*2^224))).test r =
      decide (initialWord b (f.total b) < 2^230) := by
    rw [Word.test_lt,hc,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide)]
    rfl
  refine ⟨hc,ht,cond,?_⟩
  rw [cond,Data.answer]
  by_cases hx : initialWord b (f.total b) < 2^230
  · rw [decide_eq_true hx,ite_eq_left rfl,ite_eq_left hx]
    have hy : f.tail b a < 2^230 := tailFits hrow hx (aligned b _)
    have hi := Gates.upperBound_eq hc ht (by omega)
    have ord : Decision.value (initialWord b (f.total b)-256) ≤
        Decision.value (initialWord b (f.total b)+f.tail b a+256) := by
      unfold Decision.value
      have h : initialWord b (f.total b)-256 ≤ initialWord b (f.total b)+f.tail b a+256 := by omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [Gates.compareInterval_eq (d := filterBounds (initialWord b (f.total b)) (f.tail b a))
      (c := a.coin) 0 false (Gates.lower_eq hc) hi ha (convertPrefix_lt (by
        change initialWord b (f.total b) + f.tail b a + 256 < 2^232
        omega)) ord]
    rw [quick_eq,Data.quick]
  · rw [decide_eq_false hx,ite_eq_right hx,ite_eq_right (by decide : ¬ false = true)]
    rfl

theorem continue_eq (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ht : (f.total b) = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) :
    Decision.accept (flatFin (rowX t)) (Decision.shift b) p a.coin =
      (f.answer b a).getD (Decision.rounds
        (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) a.coin 1 223) := by
  have hf : Decision.word (Gates.leading b t p) = initialWord b (f.total b) :=
    (squares_word gen hp ht).symm
  have hi : Decision.interval (flatFin (rowX t)) (Decision.shift b) p 0 =
      filterBounds (initialWord b (f.total b)) (f.tail b a) :=
    (squares_interval gen hp ht hr).symm
  change Decision.choose (Decision.word (Gates.leading b t p)) _ _ = _
  rw [Decision.choose,hf,Data.answer,show (64:ℕ)*2^224 = 2^230 by decide]
  by_cases hx : initialWord b (f.total b) < 2^230
  · rw [ite_eq_right (not_le.mpr hx),ite_eq_left hx,Decision.rounds,hi]
    rfl
  · rw [ite_eq_left (le_of_not_gt hx),ite_eq_right hx]
    rfl

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
