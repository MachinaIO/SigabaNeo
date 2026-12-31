import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Gram

/-!
# The matrix bound and auxiliary Gram coefficients of the Fixed circuit
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {w : ℕ} {t : Secret w} {key : Buffer} {heap : List Alloc} {f : Data}
    {C : Context} {r : C.Input}

theorem stored {m : Mem} (data : ∀ l, modified (payload key) l → m l = memory key f l)
    {i : ℕ} (hi : i < 984064) :
    key.initialized m 4 (9805840+i) (residue (centered (f i).val) aux) := by
  have eq : values f (9805840+i) = residue (centered (f i).val) aux := by
    rw [values,Nat.add_sub_cancel_left]
  rw [← eq]
  have hv : values f (9805840+i) < 2^32 := by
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
  bound : key.initialized m 8 5394952 (rowBound (flatFin (rowX t)))
  status : ∀ l, key.field 4 10789906 l → m l = (machine key heap).init l
  aux : ∀ j k : Fin w, ∀ s : Fin 1024, key.initialized m 4 (9805840+Identity.position j k s)
    ((Gates.gramLimb 1811939329 t (j,k)).coeffs s).val

/-- The physical content of the norm launch, independent of any circuit. -/
theorem physical (hw : w = 31) {pub : Public w} (gen : Generated 2 pub t)
    (h : Input key heap f) (hp : fromPrimary f t) :
    Maximum.Executes (machine key heap) (writes key) (fun y => Measured key heap t y.mem) := by
  have ht := (generated_row (η := 2) (b := 2) gen.generated.choose_spec).2
  obtain ⟨budget,run⟩ := execute h (below hp hw ht)
  refine ⟨budget,run.map ?_⟩
  rintro y ⟨ended,⟨word,data⟩,unchanged⟩
  refine ⟨ended,⟨?_,fun l a => unchanged _ (status _ _ a),fun j k s => ?_⟩,unchanged⟩
  · rw [← (normWord_spec ht).1,← exact_limit hp hw]
    exact (Buffer.maximum_has _ _).mp word
  · rw [← auxiliaryWord ht hp]
    apply stored data
    unfold Identity.position
    rw [congrArg (fun n => j.val*n) hw]
    omega

theorem matrix (hw : w = 31) {pub : Public w} (gen : Generated 2 pub t)
    (h : Input key heap f) (hp : fromPrimary f t)
    {v : Gates.Cache C w} (hv : Gates.SignedGram r v t) :
    ∃ d, decodeEntry normArt = some d ∧
      Maximum.Executes ((launch key heap).prog d) (writes key) (fun y =>
        key.initialized y.mem 8 5394952 ((Gates.matrixBound v).bits r).toNat ∧
        (∀ l, key.field 4 10789906 l → y.mem l = (launch key heap).init d l) ∧
        ∃ a : Fin w × Fin w → Negacyclic (ZMod 1811939329) 1024,
          (∀ j k : Fin w, ∀ s : Fin 1024, key.initialized y.mem 4 (9805840+Identity.position j k s)
            ((a (j,k)).coeffs s).val) ∧
          (Gates.gramAux v).bits r = Gates.tiles auxTable finProdFinEquiv a) := by
  have ht := (generated_row (η := 2) (b := 2) gen.generated.choose_spec).2
  refine ⟨_,norm_ptx_decoded,(physical hw gen h hp).map fun y m => ⟨?_,m.status,
    Gates.gramLimb 1811939329 t,m.aux,Gates.gramAux_eq ht hv⟩⟩
  rw [Gates.matrixBound_eq ht (by omega) hv]
  exact m.bound

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
