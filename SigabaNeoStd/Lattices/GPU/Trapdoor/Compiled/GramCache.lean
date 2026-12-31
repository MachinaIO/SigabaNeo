import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramTransforms
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormGram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHandoff

/-!
# The Gram cache of the legitimate Gaussian sampler

The inverse grid, the norm launch and the forward grid over the auxiliary
prime together leave the row bound of the trapdoor and the auxiliary
transform of its Gram table, with no assumption on intermediate data.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.GramCache
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Transform

noncomputable section

variable {t : Secret 31} {pub : Public 31} {key base : Buffer} {R : Mem} {heap : List Alloc}

/-- The norm launch reads the destination `dst` of the inverse grid, left
in memory `m`, as its coefficient region, and starts from a cleared
maximum. -/
structure Placed (dst : Buffer) (m : Mem) (key : Buffer) (heap : List Alloc) : Prop where
  admit : (Sum.Norm.launch key heap).Admits norm_kernel
  target : key.Fits heap 43159628
  initial : key.initialized (Sum.Norm.machine key heap).init 8 5394952 0
  feeds : dst.Feeds m key (Sum.Norm.machine key heap).init 4 (31*31*1024) 0 9805840

/-- Every forward grid over the auxiliary prime fed by the coefficient
region of `key` in memory `m` stores the auxiliary transform of the Gram
table of `t`. -/
def Forwards (base : Buffer) (R : Mem) (t : Secret 31) (key : Buffer) (m : Mem) : Prop :=
  ∀ (fwd : Ntt.Batch (31*31)) (view : Buffer), fwd.Layout true 1811939329 →
    (Roots.origin base true true).Feeds R view (fwd.start true) 8 2050 0 0 →
    Roots.Views view true fwd.ports →
    key.Feeds m fwd.ports.src (fwd.start true) 4 (31*31*1024) 9805840 0 →
    ∃ z, Result (Ntt.machine (31*31) 1 fwd.packed fwd.heap true) z ∧
      (∀ j k : Fin 31, ∀ s : Fin 1024,
        fwd.ports.dst.initialized z.mem 4 (Identity.position j k s)
          (Transform.auxiliary t j k s).val) ∧
      (∀ l, (∀ c : Fin (31*31), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes fwd.ports.dst c.val l) →
        z.mem l = fwd.start true l)

/-- The forward grid on the memory left by the norm launch. -/
theorem auxiliary (tables : Roots.Tables base R) (gen : Generated 2 pub t) {m : Mem}
    (h : Sum.Norm.Measured key heap t m) : Forwards base R t key m := by
  have ht := (generated_row (η := 2) (b := 2) gen.generated.choose_spec).2
  intro fwd view layout link v feeds
  have ready := layout.ready (a := true) tables link v
  obtain ⟨z,done,out,frame⟩ := GramTransforms.auxiliary
    (Gates.gramLimb 1811939329 t) h.aux fwd ready feeds
  refine ⟨z,done,fun j k s => ?_,frame⟩
  rw [auxiliary_eq ht]
  exact out j k s

/-- From the spectrum of the Gram table, the inverse grid ends, and every
norm launch placed on its destination leaves the row bound and a region
on which the forward grid stores the auxiliary transform. -/
theorem cache (tables : Roots.Tables base R) (gen : Generated 2 pub t) {gram : Buffer} {M : Mem}
    (h : ∀ j k : Fin 31, ∀ s : Fin 1024,
      gram.initialized M 4 (Identity.position j k s) (gramSlot t j k s).val)
    (inv : Ntt.Batch (31*31)) {view : Buffer} (layout : inv.Layout false 2013265921)
    (link : (Roots.origin base false false).Feeds R view (inv.start false) 8 2050 0 0)
    (v : Roots.Views view false inv.ports)
    (feeds : gram.Feeds M inv.ports.src (inv.start false) 4 (31*31*1024) 0 0) :
    ∃ z, Result (Ntt.machine (31*31) 1 inv.packed inv.heap false) z ∧
      (∀ (key : Buffer) (heap : List Alloc), Placed inv.ports.dst z.mem key heap →
        Maximum.Executes (Sum.Norm.machine key heap) (Sum.Norm.writes key) (fun y =>
          Sum.Norm.Measured key heap t y.mem ∧ Forwards base R t key y.mem)) ∧
      (∀ l, (∀ c : Fin (31*31), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes inv.ports.dst c.val l) →
        z.mem l = inv.start false l) := by
  obtain ⟨z,done,next,frame⟩ := GramTransforms.primary h inv
    (layout.ready (a := false) tables link v) feeds
  refine ⟨z,done,fun key heap p => ?_,frame⟩
  obtain ⟨f,input,hp⟩ := next key heap p.admit p.target p.initial p.feeds
  exact (Sum.Norm.physical rfl gen input hp).map fun y m => ⟨m,auxiliary tables gen m⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.GramCache
