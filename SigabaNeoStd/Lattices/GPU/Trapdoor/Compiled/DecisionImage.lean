import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner

/-!
# From the norm workspace to the first accept, retry or refine status

Only the active signed partials are handed to the first decision.
The next launch can use a fresh argument table and randomness.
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

open Transform

variable {key draw work coins : Buffer} {heap : List Alloc}

open WorkLayout

/-- Two 64-bit words for each tile of every active plane. -/
def carries (b w : ℕ) (work : Buffer) (out input : Mem) :=
  work.Feeds out work input 8 (2*(4*w*count b)) (2*pitch b w) (2*pitch b w)

theorem fromWorkspace {out : Mem} (gen : Generated b pub t)
    (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (arrived : ∀ j < count b, Column b work out j (NormV.product b t p j))
    (same : carries b w work out (machine b w key draw work coins heap).init)
    (access : Access b w key draw work coins heap 0)
    (ctl : Controls b w key draw work coins heap a) :
    Prepared b w key draw work coins heap (NormV.squares b t p) a := by
  refine ⟨⟨access,?_,fun _ _ => tile_zero _,fun j _ => NormV.small gen hp j⟩,ctl,rfl⟩
  intro j hj i hi
  have limit := Nat.mul_le_mul_left (4*w) (show j+1 ≤ count b from hj)
  rw [Nat.mul_succ] at limit
  obtain ⟨x,y⟩ := arrived j hj i hi
  change available work _ (pitch b w+(4*w*j+i)) (tile (NormV.product b t p j) i)
  unfold available
  rw [Nat.mul_add 2 (pitch b w)] at x y ⊢
  rw [Nat.add_assoc (2*pitch b w)] at y
  rw [Nat.add_assoc (2*pitch b w)]
  exact ⟨Buffer.Feeds.read same (by omega) x,Buffer.Feeds.read same (by omega) y⟩

/-- The comparison on the stored norm and on the circuit image agree, including
the saturation check, the refinement branch and the final acceptance bit. -/
theorem fromImage {x : Split.Data} (h : NormV.Ready b w draw work heap x)
    (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hx : NormV.Products b x t p)
    (ok : a.status = 0) (hr : a.row = rowBound (flatFin (rowX t)))
    {setup : Gates.Prepared C w} {coin : Word C 192}
    {k aux : Gates.Tiles C (w*136)} {y : Gates.Rows C (136+w)}
    (hk : k.bits r = Gates.secretBits t)
    (hd : aux.bits r = Gates.tiles auxTable finProdFinEquiv (Gates.keyLimb 1811939329 t))
    (hy : y.bits r = Gates.rowBits finSumFinEquiv p)
    (hz : setup.bits r = Gates.preparedBits t) (hc : (coin.bits r).toNat = a.coin.val) :
    ∃ z, Result (NormV.run b w draw work heap) z ∧
    ∀ next, carries b w work z.mem (machine b w key draw work coins next).init →
      Access b w key draw work coins next 0 → Controls b w key draw work coins next a →
      let f := NormV.squares b t p
      let v := Gates.proposalImage b k aux y
      Reply b w key draw work coins next f a ∧
      Compared b f a r (Gates.inner v (Gates.initialVector b v)) (Gates.highPart setup) coin ∧
      (Gates.acceptProposal b k aux setup y coin).bits r =
        BitVec.ofBool ((f.answer b a).getD (Decision.rounds
          (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) a.coin 1 223)) := by
  obtain ⟨z,out,_,arrived⟩ := NormV.inner h gen hp hx
  refine ⟨z,out,?_⟩
  intro next same access ctl
  have ready := fromWorkspace gen hp arrived same access ctl
  have hv := Gates.proposalImage_eq gen hk hd hy hp
  obtain ⟨go,eq,val⟩ := acceptImage gen hp ready ok (NormV.total gen hp) hr hz hv hc
  refine ⟨go,eq,?_⟩
  rw [Gates.acceptProposal_eq gen hp hk hd hz hy hc]
  rwa [Gates.acceptImage_eq gen hp hz hv hc] at val

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
