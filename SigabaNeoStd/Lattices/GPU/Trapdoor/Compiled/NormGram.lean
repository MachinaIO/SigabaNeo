import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Gram

/-!
# The matrix bound and auxiliary Gram coefficients of the Fixed circuit
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {t : Secret w} {key : Buffer} {heap : List Alloc} {f : Data}
    {C : Context} {r : C.Input}

theorem stored {m : Mem} (data : ∀ l, modified (payload (w := w) key) l → m l = memory w key f l)
    {i : ℕ} (hi : i < w*w*1024) :
    key.initialized m 4 (gramHi w+i) (residue (centered (f i).val) aux) := by
  have eq : values w f (gramHi w+i) = residue (centered (f i).val) aux := by
    rw [values,Nat.add_sub_cancel_left]
  rw [← eq]
  have hv : values w f (gramHi w+i) < 2^32 := by
    rw [eq]
    exact (residue_centered (f i).val_lt).2.trans (by decide)
  refine Buffer.readImage hv fun l a => (data l (visited key hi l a)).trans ?_
  obtain ⟨_,_,rfl⟩ := a
  rfl

theorem auxiliaryWord (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2:ℤ))
    (hp : fromPrimary f t) (j k : Fin w) (s : Fin 1024) :
    residue (centered (f (Identity.position j k s)).val) aux =
      ((Gates.gramLimb 1811939329 t (j,k)).coeffs s).val := by
  rw [hp]
  have e := (residue_centered ((primary t j k).coeffs s).val_lt).1
  change (residue ((signed t j k).coeffs s) aux : ℤ) =
    (signed t j k).coeffs s % (1811939329 : ℕ) at e
  apply Int.ofNat_inj.mp
  change (residue ((signed t j k).coeffs s) aux : ℤ) =
    (↑(↑((gram t j k).coeffs s) : ZMod 1811939329).val : ℤ)
  rw [e,signed_eq ht,ZMod.val_intCast]

/-- The memory left by the norm launch on the primary limb of the Gram
table of `t`: the row bound of the trapdoor, the untouched status word
and the auxiliary residues in the order of the table. -/
structure Measured (key : Buffer) (heap : List Alloc) (t : Secret w) (m : Mem) : Prop where
  bound : key.initialized m 8 (rowIndex w) (rowBound (flatFin (rowX t)))
  status : ∀ l, key.field 4 (flagIndex w) l → m l = (machine w key heap).init l
  aux : ∀ j k : Fin w, ∀ s : Fin 1024, key.initialized m 4 (gramHi w+Identity.position j k s)
    ((Gates.gramLimb 1811939329 t (j,k)).coeffs s).val

/-- The physical content of the norm launch, independent of any circuit. -/
theorem physical {b : ℕ} {pub : Public w} (gen : Generated b pub t)
    (h : Input w key heap f) (hp : fromPrimary f t) :
    Maximum.Executes (machine w key heap) (writes w key) (fun y => Measured key heap t y.mem) := by
  have ht := (generated_row (η := 2) (b := b) gen.generated.choose_spec).2
  obtain ⟨budget,run⟩ := execute h (below hp ht)
  refine ⟨budget,run.map ?_⟩
  rintro y ⟨ended,⟨word,data⟩,unchanged⟩
  refine ⟨ended,⟨?_,fun l a => unchanged _ (status _ _ a),fun j k s => ?_⟩,unchanged⟩
  · rw [← (normWord_spec ht).1,← exact_limit hp]
    exact (Buffer.maximum_has _ _).mp word
  · rw [← auxiliaryWord ht hp]
    exact stored data (Identity.position_lt j k s)

theorem matrix {b : ℕ} {art : Artifact} (decoded : decodeEntry art = some (kernel w))
    {pub : Public w} (gen : Generated b pub t)
    (h : Input w key heap f) (hp : fromPrimary f t)
    {v : Gates.Cache C w} (hv : Gates.SignedGram r v t) :
    ∃ d, decodeEntry art = some d ∧
      Maximum.Executes ((launch w key heap).prog d) (writes w key) (fun y =>
        key.initialized y.mem 8 (rowIndex w) ((Gates.matrixBound v).bits r).toNat ∧
        (∀ l, key.field 4 (flagIndex w) l → y.mem l = (launch w key heap).init d l) ∧
        ∃ a : Fin w × Fin w → Negacyclic (ZMod 1811939329) 1024,
          (∀ j k : Fin w, ∀ s : Fin 1024, key.initialized y.mem 4 (gramHi w+Identity.position j k s)
            ((a (j,k)).coeffs s).val) ∧
          (Gates.gramAux v).bits r = Gates.tiles auxTable finProdFinEquiv a) := by
  have ht := (generated_row (η := 2) (b := b) gen.generated.choose_spec).2
  refine ⟨_,decoded,(physical gen h hp).map fun y m => ⟨?_,m.status,
    Gates.gramLimb 1811939329 t,m.aux,Gates.gramAux_eq ht hv⟩⟩
  rw [Gates.matrixBound_eq ht gen.digits hv]
  exact m.bound

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
