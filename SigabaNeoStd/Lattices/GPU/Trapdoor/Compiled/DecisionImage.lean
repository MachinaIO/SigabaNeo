import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner

/-!
# From the norm workspace to the first accept, retry or refine status

The next launch can receive fresh arguments and randomness. Only the 124
signed partials left in the workspace have to be passed on byte for byte.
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

open Transform

variable {key draw work coins : Buffer} {heap : List Alloc}

/-- The 248 consecutive 64-bit words read by the active reduction lanes. -/
def carries (work : Buffer) (out input : Mem) :=
  ∀ i < 248, ∀ l, work.field 8 (698368+i) l → input l = out l

theorem transfer {out input : Mem} (same : carries work out input)
    {j x : ℕ} (hj : j < 248) (h : work.initialized out 8 (698368+j) x) :
    work.initialized input 8 (698368+j) x := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [same j hj _ ⟨i,hi,rfl⟩]
  exact h.2 i hi

theorem fromWorkspace {out : Mem} {parts : ℕ → ℤ}
    (arrived : ∀ i < 124, available work out (349184+i) (parts i))
    (same : carries work out (machine key draw work coins heap).init)
    (access : Access key draw work coins heap 0) (ctl : Controls key draw work coins heap a) :
    Prepared key draw work coins heap ⟨0,parts⟩ a := by
  refine ⟨⟨access,fun i hi => ?_⟩,ctl,rfl⟩
  obtain ⟨x,y⟩ := arrived i hi
  have pl : 2*(349184+i) = 698368+2*i := by omega
  have ph : 2*(349184+i)+1 = 698368+(2*i+1) := by omega
  change available work _ (349184+i) (parts i)
  unfold available
  rw [pl] at x
  rw [ph] at y
  rw [ph,pl]
  exact ⟨transfer same (by omega) x,transfer same (by omega) y⟩

theorem total_eq {parts : ℕ → ℤ} (pad : ∀ k, 124 ≤ k → parts k = 0) :
    (Data.mk 0 parts).total = Reduction.block parts := by
  unfold Data.total
  apply congrArg Reduction.block
  funext i
  simp only [Data.terms]
  split
  · rfl
  · exact (pad i (by omega)).symm

/-- Both launches for an active proposal. In particular, the second
launch is not given an assumption about the value of the squared norm. -/
theorem fromImage {x : NormV.Data} (hw : w = 31) (h : NormV.Input 2 31 draw work heap x)
    (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2) (hx : x.ofProducts t p)
    (ok : a.status = 0) (hr : a.row = rowBound (flatFin (rowX t)))
    {setup : Gates.Prepared C w} {coin : Word C 192}
    {k aux : Gates.Tiles C (w*136)} {y : Gates.Rows C (136+w)}
    (hk : k.bits r = Gates.secretBits t)
    (hd : aux.bits r = Gates.tiles auxTable finProdFinEquiv (Gates.keyLimb 1811939329 t))
    (hy : y.bits r = Gates.rowBits finSumFinEquiv p)
    (hz : setup.bits r = Gates.preparedBits t) (hc : (coin.bits r).toNat = a.coin.val) :
    ∃ d, decodeEntry norm_vArt = some d ∧ ∃ z, Result ((NormV.launch 31 draw work heap).prog d) z ∧
    ∃ parts : ℕ → ℤ, (∀ i < 124, available work z.mem (349184+i) (parts i)) ∧
    ∀ next, carries work z.mem (machine key draw work coins next).init →
      Access key draw work coins next 0 → Controls key draw work coins next a →
      let f := Data.mk 0 parts
      let v := Gates.proposalImage 2 k aux y
      Reply key draw work coins next f a ∧
      Compared f a r (Gates.inner v (Gates.initialVector 2 v)) (Gates.highPart setup) coin ∧
      (Gates.acceptProposal 2 k aux setup y coin).bits r =
        BitVec.ofBool ((f.answer a).getD (Decision.rounds
          (Decision.interval (flatFin (rowX t)) (Decision.shift 2) p) a.coin 1 223)) := by
  obtain ⟨d,dec,z,out,_,_,_,parts,arrived,pad,_,ht,ha⟩ :=
    NormV.inner hw h gen hp hx hk hd hy
  refine ⟨d,dec,z,out,parts,arrived,?_⟩
  intro next same access ctl
  have ready := fromWorkspace arrived same access ctl
  have total := total_eq pad
  have hv := Gates.proposalImage_eq gen hk hd hy hp
  rw [← total] at ha
  obtain ⟨go,eq,val⟩ := acceptImage gen hp ready ok (total.trans ht) hr hz hv ha hc
  refine ⟨go,eq,?_⟩
  rw [Gates.acceptProposal_eq gen hp hk hd hz hy hc]
  rwa [Gates.acceptImage_eq gen hp hz hv hc] at val

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
