import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramCache
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PublicProduct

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

abbrev Output (w : ℕ) := Option (Public w × Secret w)

variable {w radix : ℕ} {pub : Public w} {t : Secret w} {src left base : Buffer} {M L R U : Mem} {out : Output w}

/-- A view of the public part of the key combines the original left
transform with the values stored by the subtraction launch. -/
def PublicRow (pub : Public w) (left : Buffer) (L : Mem) (right : Buffer) (R : Mem) :=
  ∀ (dst : Buffer) (N : Mem),
    left.Feeds L dst N 4 (136*1024) 0 0 →
    right.Feeds R dst N 4 (w*1024) 0 (136*1024) →
    ImageProduct.Rows dst N mainTable pub

def PublicProduct (radix : ℕ) (pub : Public w) (src : Buffer) (M : Mem) (left : Buffer) (L : Mem) :=
  ∀ b : Product.Vector w 136, b.Ready → b.op = .direct →
    src.Feeds M (b.left.buf 0) b.job.prog.init 4 (w*136*1024) 0 0 →
    left.Feeds L (b.right.buf 0) b.job.prog.init 4 (136*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ heap : List Alloc, let v := b.dst.buf 0
      (Subtract.launch w v heap).Admits (Subtract.kernel radix) → v.Fits heap (4*w*1024) →
      v.Feeds z.mem v ((Subtract.launch w v heap).init (Subtract.kernel radix)) 4 (w*1024) 0 0 →
      ∃ s, Result ((Subtract.launch w v heap).prog (Subtract.kernel radix)) s ∧ PublicRow pub left L v s.mem)

theorem publicProduct (gen : Generated radix pub t) (secret : SecretWords src M mainTable t)
    (a : ∀ (i : Fin 136) (k : Fin 1024), left.initialized L 4 (i.val*1024+k.val)
      (mainTable.transform (pub (.inl i)) k).val) :
    PublicProduct radix pub src M left L := by
  intro b ready op matrix column
  apply (Subtract.generated b ready op gen (secret.transfer matrix)
    (fun i k => column.atZero (by omega) (a i k))).map
  intro z stored heap v legal fit link
  obtain ⟨s,result,right⟩ := stored heap legal fit link
  refine ⟨s,result,fun dst N lo hi => ImageProduct.Rows.join ?_ ?_⟩
  · exact fun i k => lo.atZero (by omega) (a i k)
  · intro j k
    have word := right j k
    have h : j.val*1024+k.val < w*1024 := by omega
    exact hi.read h (by rw [Nat.zero_add]; exact word)

/-- The host observes the flag through the final view of the same word.
No assumption is made about the flag's value. -/
def Published (key : Buffer) (M : Mem) (pub : Public w) (t : Secret w) (out : Output w) :=
  ∀ (v : Buffer) (N : Mem), key.Feeds M v N 4 1 (KeyLayout.flagIndex w) (KeyLayout.flagIndex w) →
    (v.initialized N 4 (KeyLayout.flagIndex w) 0 ∧ out = some (pub,t)) ∨
    (v.initialized N 4 (KeyLayout.flagIndex w) 1 ∧ out = none)

/-- A host read after the norm launch sees the status of the uniform
sampler. The norm grid writes only the row bound and the auxiliary limb.
The two feeds refer to disjoint time intervals. -/
theorem Published.norm (h : Published base U pub t out)
    {key : Buffer} {heap : List Alloc} (m : Sum.Norm.Measured key heap t M)
    (input : base.Feeds U key (Sum.Norm.machine w key heap).init 4 1 (KeyLayout.flagIndex w) (KeyLayout.flagIndex w)) :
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
def Cache (base : Buffer) (R U : Mem) (pub : Public w) (t : Secret w) (out : Output w) (gram : Buffer) (M : Mem) :=
  MatrixWords gram M (gramSlot t) ∧
  ∀ (inv : Ntt.Batch (w*w)) (view : Buffer), inv.Layout false 2013265921 →
    (Roots.origin base false false).Feeds R view (inv.start false) 8 2050 0 0 →
    Roots.Views view false inv.ports →
    gram.Feeds M inv.ports.src (inv.start false) 4 (w*w*1024) 0 0 →
    ∃ z, Result (Ntt.machine (w*w) 1 inv.packed inv.heap false) z ∧
      ∀ (key : Buffer) (heap : List Alloc), GramCache.Placed w inv.ports.dst z.mem key heap →
        base.Feeds U key (Sum.Norm.machine w key heap).init 4 1 (KeyLayout.flagIndex w) (KeyLayout.flagIndex w) →
        Maximum.Executes (Sum.Norm.machine w key heap) (Sum.Norm.writes w key) (fun y =>
          Sum.Norm.Measured key heap t y.mem ∧ Published key y.mem pub t out ∧
            GramCache.Forwards base R t key y.mem)

def GramProduct (base : Buffer) (R U : Mem) (pub : Public w) (t : Secret w) (out : Output w) (src : Buffer) (M : Mem) :=
  ∀ b : Product.Batch w 136 w 1, b.Ready →
    b.op = .conjugate → b.opR = .transpose → b.acc = false →
    src.Feeds M (b.left.buf 0) b.job.prog.init 4 (w*136*1024) 0 0 →
    src.Feeds M (b.right.buf 0) b.job.prog.init 4 (w*136*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ (gram : Buffer) (heap : List Alloc), (Identity.launch w gram heap).Admits (Identity.kernel w) →
        gram.Fits heap (4*(w*w*1024)) →
        (b.dst.buf 0).Feeds z.mem gram ((Identity.launch w gram heap).init (Identity.kernel w))
          4 (w*w*1024) 0 0 →
        ∃ s, Result ((Identity.launch w gram heap).prog (Identity.kernel w)) s ∧
          Cache base R U pub t out gram s.mem)

theorem gramProduct (tables : Roots.Tables base R) (gen : Generated radix pub t)
    (flag : Published base U pub t out) (secret : SecretWords src M mainTable t) :
    GramProduct base R U pub t out src M := by
  intro b ready op opR acc l r
  apply (Identity.gramProduct gen.digits b ready op opR acc secret l r).map
  intro z stored gram heap admit fit link
  obtain ⟨s,result,cells⟩ := stored gram heap admit fit link
  refine ⟨s,result,MatrixWords.gram cells,fun inv view layout trans views feeds => ?_⟩
  obtain ⟨y,done,rest,-⟩ := GramCache.cache tables gen cells inv layout trans views feeds
  refine ⟨y,done,fun key live place hand => ?_⟩
  exact (rest key live place).map fun z post => ⟨post.1,flag.norm post.1 hand,post.2⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
