import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillExecute
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefill
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Refinement

/-!
# Agreement between the compiled refill and the acceptance circuit
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context Word)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request combined threadZero)

set_option exponentiation.threshold 1024
noncomputable section

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request} {f : Data}
    {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}
    {p : Generated.Coordinates w} {X : ℕ}

theorem outcome_eq (hk : 1 ≤ k) :
    outcome k X f a = Gates.decisionAt k (decide (k = 224)) (interval X f a) a.coin := by
  unfold outcome Gates.decisionAt
  change _ = match quick X f a with
    | some q => some q
    | none => Gates.audited k (decide (k = 224)) (interval X f a) a.coin
  cases quick X f a with
  | some q => rfl
  | none =>
    simp only [Gates.audited,strict,interval,lastChoice,decide_eq_true_eq,↓reduceIte,
      show k ≠ 0 by omega]
    by_cases cap : k = 224
    · by_cases lt : a.coin.val < Fixed.cutoff (upper X f a) 0 <;> simp [cap,lt]
    · by_cases lt : a.coin.val < Fixed.cutoff (lower X) 0
      · simp [cap,lt,not_le.mpr lt]
      · simp [cap,lt,not_lt.mp lt]

def select (o : Option Bool) (next : BitVec 1) : BitVec 1 :=
  match o with
  | none => next
  | some q => BitVec.ofBool q

theorem select_code (o : Option Bool) (next : BitVec 1) :
    (if (Gates.Binary.code o).toNat.testBit 1 then next
      else (Gates.Binary.code o).extractLsb' 0 1) = select o next := by
  rcases o with _|(_|_) <;> rfl

/-- The computational statement uses any continuation and the actual bit
strings of the accumulator, contracted tail, and saved comparison coin. -/
theorem round (hk : 1 ≤ k ∧ k ≤ 224) (hb : Decision.shift b = 0)
    (hU : upper X f a < 2^232)
    {acc : Word C 352} {tail : Word C 256} {coin : Word C 192} (later : Word C 1)
    (ha : (acc.bits r).toNat = X) (ht : (tail.bits r).toNat = span f a)
    (hc : (coin.bits r).toNat = a.coin.val) :
    (Gates.roundOutput b k (224-k) acc tail coin later).bits r =
      select (outcome k X f a) (later.bits r) := by
  have word : ((Gates.costWord b acc).bits r).toNat = operand X := by
    rw [Gates.costWord,Gates.slice_nat,hb,ha]
    rfl
  have fit : operand X + span f a + 256 < 2^256 := hU.trans (by decide)
  have le : Decision.value (interval X f a).lo ≤ Decision.value (interval X f a).hi := by
    unfold Decision.value
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show lower X ≤ upper X f a by unfold lower upper; omega)
  have cmp := Gates.compareInterval_eq (d := interval X f a) (c := a.coin)
    k (decide (224-k = 0)) (Gates.lower_eq word) (Gates.upperBound_eq word ht fit)
    hc (DecisionFirst.convertPrefix_lt hU) le
  have cap : decide (224-k = 0) = decide (k = 224) := by
    rw [decide_eq_decide]; omega
  rw [cap,← outcome_eq hk.1] at cmp
  unfold Gates.roundOutput Gates.decideRound
  apply Word.share_eq
  intro D s code next v n
  rw [Word.bits_choose,Gates.isSet_eq,Word.bits_slice,v,n,cap,cmp,select_code]

/-- All legal schedules agree with the same decoded refill for a given
input. The circuit may use an arbitrary later result if the refill ties. -/
theorem correct (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (h : Input key draw work k heap f a) (ok : a.status = 5)
    (m : Model b t p k f a) (hw : w ≤ 31) (parts : Partials b t p k f)
    {acc : Word C 352} {tail : Word C 256} {coin : Word C 192} (later : Word C 1)
    (ha : acc.bits r = Gates.accumulated b t p k)
    (ht : (tail.bits r).toNat = Gates.tailAt b t p k)
    (hc : (coin.bits r).toNat = a.coin.val) :
    let x := f.acc 11
    let o := outcome k x f a
    (∃ d, decodeEntry decision_refillArt = some d ∧
      Maximum.Executes ((launch key draw work k heap).prog d)
        (combined (updated draw work k x f a) threadZero)
        (fun y => Reply draw work k a x (span f a) o
          (machine key draw work k heap).init y.mem)) ∧
      o = Gates.decisionAt k (decide (k = 224))
        (Decision.interval (flatFin (rowX t)) (Decision.shift b) p k) a.coin ∧
      (Gates.roundOutput b k (224-k) acc tail coin later).bits r =
        select o (later.bits r) := by
  obtain ⟨sum,_,bd,lim⟩ := m.sound gen hp h hw parts
  refine ⟨⟨_,decision_refill_ptx_decoded,execute h ok lim⟩,?_,?_⟩
  · rw [← bd]
    exact outcome_eq h.round.1
  · refine round h.round m.base lim later ?_ (ht.trans (m.span_eq h).symm) hc
    rw [ha,← sum,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.acc_lt]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
