import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramCache
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PublicProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalForward

/-!
# From the two transformed operands to the public row and Gram matrices

Both products reuse the same transformed secret. The left operand is
read directly for the public row, conjugated for the Gram product, and
transposed on the other side of the Gram product. The row bound and
the auxiliary cache are obtained from the same inverse transform.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

abbrev Output := Option (Public 31 × Secret 31)

variable {pub : Public 31} {t : Secret 31} {src left base : Buffer} {M L R U : Mem} {out : Output}

/-- A view of the public part of the key combines the original left
transform with the values stored by the subtraction launch. -/
def PublicRow (pub : Public 31) (left : Buffer) (L : Mem) (right : Buffer) (R : Mem) :=
  ∀ (dst : Buffer) (N : Mem),
    left.Feeds L dst N 4 (136*1024) 0 0 →
    right.Feeds R dst N 4 (31*1024) 0 (136*1024) →
    ImageProduct.Rows dst N mainTable pub

def PublicProduct (pub : Public 31) (src : Buffer) (M : Mem) (left : Buffer) (L : Mem) :=
  ∀ b : Product.Vector 31 136, b.Ready → b.op = .direct →
    src.Feeds M (b.left.buf 0) b.job.prog.init 4 (31*136*1024) 0 0 →
    left.Feeds L (b.right.buf 0) b.job.prog.init 4 (136*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ heap : List Alloc, let v := b.dst.buf 0
      (Subtract.launch v heap).Admits subtract_kernel → v.Fits heap (4*31*1024) →
      v.Feeds z.mem v ((Subtract.launch v heap).init subtract_kernel) 4 (31*1024) 0 0 →
      ∃ s, Result ((Subtract.launch v heap).prog subtract_kernel) s ∧ PublicRow pub left L v s.mem)

theorem publicProduct (gen : Generated 2 pub t) (secret : SecretWords src M mainTable t)
    (a : ∀ (i : Fin 136) (k : Fin 1024), left.initialized L 4 (i.val*1024+k.val)
      (mainTable.transform (pub (.inl i)) k).val) :
    PublicProduct pub src M left L := by
  intro b ready op matrix column
  apply (Subtract.generated b ready op gen (secret.transfer matrix)
    (fun i k => column.atZero (by omega) (a i k))).map
  intro z stored heap v legal fit link
  obtain ⟨s,result,right⟩ := stored heap legal fit link
  refine ⟨s,result,fun dst N lo hi => ImageProduct.Rows.join ?_ ?_⟩
  · exact fun i k => lo.atZero (by omega) (a i k)
  · intro j k
    have word := right j k
    have h : j.val*1024+k.val < 31*1024 := by omega
    exact hi.read h (by rw [Nat.zero_add]; exact word)

/-- The host observes the flag through the final view of the same word.
No assumption is made about the flag's value. -/
def Published (key : Buffer) (M : Mem) (pub : Public 31) (t : Secret 31) (out : Output) :=
  ∀ (v : Buffer) (N : Mem), key.Feeds M v N 4 1 10789906 10789906 →
    (v.initialized N 4 10789906 0 ∧ out = some (pub,t)) ∨
    (v.initialized N 4 10789906 1 ∧ out = none)

/-- A host read after the norm launch sees the status of the uniform
sampler. The norm grid writes only the row bound and the auxiliary limb.
The two feeds refer to disjoint time intervals. -/
theorem Published.norm (h : Published base U pub t out)
    {key : Buffer} {heap : List Alloc} (m : Sum.Norm.Measured key heap t M)
    (input : base.Feeds U key (Sum.Norm.machine key heap).init 4 1 10789906 10789906) :
    Published key M pub t out := by
  intro v N last
  apply h v N
  refine ⟨input.address.trans last.address,fun i hi j hj => ?_⟩
  have : i = 0 := by omega
  subst i
  exact (last.data 0 hi j hj).trans
    ((m.status _ ⟨j,hj,rfl⟩).trans (input.data 0 hi j hj))

/-- Read the diagonal update in the primary limb, then put its inverse
in the storage reserved for the auxiliary limb. Only that second limb
is transformed after the norm launch. -/
def Cache (base : Buffer) (R U : Mem) (pub : Public 31) (t : Secret 31) (out : Output) (gram : Buffer) (M : Mem) :=
  MatrixWords gram M (gramSlot t) ∧
  ∀ (inv : Ntt.Batch (31*31)) (view : Buffer), inv.Layout false 2013265921 →
    (Roots.origin base false false).Feeds R view (inv.start false) 8 2050 0 0 →
    Roots.Views view false inv.ports →
    gram.Feeds M inv.ports.src (inv.start false) 4 (31*31*1024) 0 0 →
    ∃ z, Result (Ntt.machine (31*31) 1 inv.packed inv.heap false) z ∧
      ∀ (key : Buffer) (heap : List Alloc), GramCache.Placed inv.ports.dst z.mem key heap →
        base.Feeds U key (Sum.Norm.machine key heap).init 4 1 10789906 10789906 →
        Maximum.Executes (Sum.Norm.machine key heap) (Sum.Norm.writes key) (fun y =>
          Sum.Norm.Measured key heap t y.mem ∧ Published key y.mem pub t out ∧
            GramCache.Forwards base R t key y.mem)

def GramProduct (base : Buffer) (R U : Mem) (pub : Public 31) (t : Secret 31) (out : Output) (src : Buffer) (M : Mem) :=
  ∀ b : Product.Batch 31 136 31 1, b.Ready →
    b.op = .conjugate → b.opR = .transpose → b.acc = false →
    src.Feeds M (b.left.buf 0) b.job.prog.init 4 (31*136*1024) 0 0 →
    src.Feeds M (b.right.buf 0) b.job.prog.init 4 (31*136*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ (gram : Buffer) (heap : List Alloc), (Identity.launch gram heap).Admits identity_kernel →
        gram.Fits heap (4*31*31*1024) →
        (b.dst.buf 0).Feeds z.mem gram ((Identity.launch gram heap).init identity_kernel)
          4 (31*31*1024) 0 0 →
        ∃ s, Result ((Identity.launch gram heap).prog identity_kernel) s ∧
          Cache base R U pub t out gram s.mem)

theorem gramProduct (tables : Roots.Tables base R) (gen : Generated 2 pub t)
    (flag : Published base U pub t out) (secret : SecretWords src M mainTable t) :
    GramProduct base R U pub t out src M := by
  intro b ready op opR acc l r
  apply (Identity.gramProduct b ready op opR acc secret l r).map
  intro z stored gram heap admit fit link
  obtain ⟨d,dec,s,result,cells⟩ := stored gram heap admit fit link
  rw [identity_ptx_decoded,Option.some.injEq] at dec
  subst d
  refine ⟨s,result,MatrixWords.gram cells,fun inv view layout trans views feeds => ?_⟩
  obtain ⟨y,done,rest,-⟩ := GramCache.cache tables gen cells inv layout trans views feeds
  refine ⟨y,done,fun key live place hand => ?_⟩
  exact (rest key live place).map fun z post => ⟨post.1,flag.norm post.1 hand,post.2⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
