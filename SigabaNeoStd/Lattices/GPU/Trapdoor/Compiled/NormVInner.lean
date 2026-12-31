import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Columns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Image
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Planes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images

/-!
# Reconstructed proposal image and the circuit's initial quadratic term
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 665000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform WorkLayout

noncomputable section

variable {w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
    {draw work : Buffer} {heap : List Alloc} {f : Data} {C : Context} {r : C.Input}

def Data.ofProducts (f : Data) (t : Secret w) (p : Generated.Coordinates w) :=
  ∀ i : Fin (w*1024),
    (f.main i.val).val = imageLimb mainTable t (Lifting.storedLow 2 2013265921 p) (Gates.cellOrder w i) ∧
    (f.aux i.val).val = imageLimb auxTable t (Lifting.storedLow 2 1811939329 p) (Gates.cellOrder w i)

theorem image (h : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (hf : f.ofProducts t p) (i : Fin (w*1024)) :
    f.image i.val = ((flatFin (rowX t))ᵀ *ᵥ p) (Gates.cellOrder w i) := by
  rw [Data.image,(hf i).1,(hf i).2]
  change firstImage t p 2 _ = _
  rw [firstImage_eq]
  exact Lifting.first_kept (Lifting.column_generated h) (Lifting.proposal_bound hp) (by decide) _

theorem column {base : ℕ} (h : Input base w draw work heap f)
    {v : Gates.DigitVector w} (hv : ∀ i, |v i| ≤ 2^44)
    (hf : ∀ i : Fin (w*1024), f.image i.val = v (Gates.cellOrder w i))
    {z : State (Id w)} (go : Output (machine base w draw work heap) (writes base w draw work) (memory base w draw work heap f) z) :
    Column base work z.mem 0 (fun i => v i * v i) := by
  intro k hk
  let c : Group w := ⟨k,by omega⟩
  have out := reports (start := pitch base w) (P := machine base w draw work heap) (n := (4*w)*1*1)
    (W := save w draw) (partials h) go c
  have hg : chunks (f.terms w) c.val = tile (fun i => v i * v i) k := by
    apply tile_matches _ _ hk
    · intro j i eq _
      simp only [Data.terms,show c.val%(4*w) = k from Nat.mod_eq_of_lt hk,← eq,hf i]
    · intro i
      rw [abs_mul]
      exact (mul_le_mul (hv i) (hv i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [hg] at out
  simpa only [Nat.mul_zero,Nat.zero_add] using out

theorem inner (hw : w = 31) (h : Input 2 31 draw work heap f)
    (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2) (hf : f.ofProducts t p)
    {key aux : Gates.Tiles C (w*136)} {y : Gates.Rows C (136+w)}
    (hk : key.bits r = Gates.secretBits t)
    (hd : aux.bits r = Gates.tiles auxTable finProdFinEquiv (Gates.keyLimb 1811939329 t))
    (hy : y.bits r = Gates.rowBits finSumFinEquiv p) :
    ∃ d, decodeEntry norm_vArt = some d ∧ ∃ z, Result ((launch 31 draw work heap).prog d) z ∧
      ∃ v : Gates.DigitVector w, (∀ i : Fin (w*1024),
        available draw z.mem (85760+i.val) (v (Gates.cellOrder w i))) ∧
      let a := Gates.proposalImage 2 key aux y
      a.bits r = Gates.vectorBits 80 v ∧
      ∃ parts : ℕ → ℤ, (∀ k < 124, available work z.mem (349184+k) (parts k)) ∧
      (∀ k, 124 ≤ k → parts k = 0) ∧ (∀ k, |parts k| ≤ 2^108) ∧
      Reduction.block parts = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2 ∧
      (Gates.inner a (Gates.initialVector 2 a)).bits r =
        BitVec.ofInt 352 (Reduction.block parts * 2^208) := by
  subst w
  have hm := Lifting.image_bound gen hp
  have hv := Gates.proposalImage_eq gen hk hd hy hp
  have eq := image gen hp hf
  obtain ⟨z,go⟩ := execute h
  refine ⟨_,norm_v_ptx_decoded,z,go.finished,_,?_,hv,?_⟩
  · intro i
    rw [← eq i]
    exact values go (by omega)
  have hc := column h hm eq go
  obtain ⟨parts,valid,pad,bd,total⟩ := hc.reduce gen.digits (by
    intro i
    rw [abs_mul]
    exact (mul_le_mul (hm i) (hm i) (abs_nonneg _) (by norm_num)).trans
      (by rw [show Decision.shift 2 = 0 from rfl]; norm_num))
  have ht : Reduction.block parts = ∑ i, (((flatFin (rowX t))ᵀ *ᵥ p) i) ^ 2 := by
    simpa only [pow_two] using total
  refine ⟨parts,by simpa only [Nat.mul_zero,Nat.zero_add] using! valid,pad,bd,ht,?_⟩
  rw [DecisionFirst.squares_accumulated gen hp ht]
  apply Gates.startSum_eq gen hp hv
  rw [Gates.iterationBits,Planes.state_zero]
  exact Gates.initialVector_eq hv hm

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
