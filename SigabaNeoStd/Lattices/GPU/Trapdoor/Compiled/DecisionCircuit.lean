import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCompare

/-!
# The first decision agrees with the acceptance circuit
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

variable {C : Context} {r : C.Input} {w : ℕ} {pub : Public w} {t : Secret w}
    {p : Generated.Coordinates w} {f : Data} {a : Request}

variable {key draw work coins : Buffer} {heap : List Alloc}

/-- What the caller observes after the first decision. The PTX writes a
status even when the proposal is rejected by the saturation check. Only
an undecided comparison modifies the workspace. -/
def Reply (key draw work coins : Buffer) (heap : List Alloc) (f : Data) (a : Request) :=
  ∃ d, decodeEntry decision_firstArt = some d ∧ ∃ z, Result ((launch key draw work coins heap).prog d) z ∧
    draw.initialized z.mem 4 drawStatus (statusOf (FP.code (f.answer a))) ∧
    (f.answer a = none → Workspace 2 31 work z.mem (f.total.toNat*2^208) (f.tail a) a) ∧
    ∀ l, stable l → ¬resultWrites draw work (f.answer a) l →
      z.mem l = (machine key draw work coins heap).init l

theorem acceptImage (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (ht : f.total = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t)))
    {setup : Gates.Prepared C w} {v : Gates.VectorReg C 80 w} {coin : Word C 192}
    (hz : setup.bits r = Gates.preparedBits t)
    (hv : v.bits r = Gates.vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (ha : (Gates.inner v (Gates.initialVector 2 v)).bits r = BitVec.ofInt 352 (f.total * 2^208))
    (hc : (coin.bits r).toNat = a.coin.val) :
    Reply key draw work coins heap f a ∧
    Compared f a r (Gates.inner v (Gates.initialVector 2 v)) (Gates.highPart setup) coin ∧
    (Gates.acceptImage 2 setup v coin).bits r =
      BitVec.ofBool ((f.answer a).getD (Decision.rounds
        (Decision.interval (flatFin (rowX t)) (Decision.shift 2) p) a.coin 1 223)) := by
  have hd := squares_nonneg ht
  obtain ⟨z,out⟩ := execute h ok hd (squares_lt gen hp ht)
  have hs := ha.trans (squares_accumulated gen hp ht)
  refine ⟨⟨_,decision_first_ptx_decoded,z,out.finished,?_,resume h hd out,untouched out⟩,?_,?_⟩
  · have eq := reply out
    unfold Data.reply at eq
    exact resultStatus eq
  · exact compared h.radius ((Gates.firstWord_eq gen hp hs).trans (squares_word gen hp ht).symm)
      ((Gates.preparedBound gen hz).trans hr.symm) hc
  · rw [Gates.acceptImage_eq gen hp hz hv hc, continue_eq gen hp ht hr]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
