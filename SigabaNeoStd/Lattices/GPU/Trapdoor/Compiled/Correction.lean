import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Convolution
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FinishRows

/-!
# The correction launches that follow the gadget sampler

The gadget launch leaves the residues of its digits in the second operand
of the workspace, two strides after the start, and with two corrections
also three strides after the start. The forward transform runs in place
on those rows. The transposed product with the cached secret is stored
at the front of the workspace, with the second limb one stride later,
and is restored in place. The last launch reads the proposal, both
restored products, the status and the signed lower rows of the gadget
launch. Every continuation is quantified over the admissible placements
of the next launch and consumes only bytes produced by earlier grids.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Correction

open SigabaNeo.Lattices.RingMatrix (reduce)
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile WorkLayout
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

noncomputable section

/-- The status word and the signed coordinates published by the last launch. -/
abbrev Output (w : ℕ) := Layout.Output ((136+w)*1024)

/-- The output of the gadget launch. Even an exhausted launch initializes
each required residue plane. On success both planes describe the digits
returned to the circuit. -/
structure Payload (b w : ℕ) (work out : Buffer) (M : Mem)
    (x : Generated.Coordinates w) (ds : Option (Finish.Digits w)) : Prop where
  status : out.initialized M 4 (ap w) (if ds.isSome then 0 else 1)
  lower : Finish.Lower x ds out M
  digits : ∃ z : Finish.Digits w, (∀ d, ds = some d → z = d) ∧
    (∀ (j : Fin w) (i : Fin 1024), work.initialized M 4 (2*pitch b w+(j.val*1024+i.val))
      (z (Fintype.equivFin _ (j,i)) % 2013265921).toNat) ∧
    (Recovery.corrections b w ≠ 1 → ∀ (j : Fin w) (i : Fin 1024),
      work.initialized M 4 (3*pitch b w+(j.val*1024+i.val))
        (z (Fintype.equivFin _ (j,i)) % 1811939329).toNat)

/-- The input to the correction combines an accepted proposal with the
status, lower rows and residues written by the gadget launch. -/
structure Reply (b w : ℕ) (draw work out : Buffer) (P M : Mem)
    (x : Generated.Coordinates w) (ds : Option (Finish.Digits w)) : Prop where
  proposal : Finish.Proposal draw P x
  payload : Payload b w work out M x ds

/-- The last launch of a profile with one correction. The restored product
arrives at the front of the workspace. The stored proposal, the status and
the lower block remain live across the grids. -/
def Publish (b w : ℕ) (draw work out : Buffer) (P M : Mem) (res : Output w)
    (src : Buffer) (N : Mem) : Prop :=
  ∀ heap : List Alloc, Finish.Placement b w draw work out heap →
    let start := (Finish.machine b w draw work out heap).init
    src.Feeds N work start 4 (136*1024) 0 0 →
    draw.Feeds P draw start 8 (136*1024) 0 0 →
    out.Feeds M out start 8 (w*1024) 139264 139264 →
    out.Feeds M out start 4 1 (ap w) (ap w) →
    ∃ s, Result (Finish.machine b w draw work out heap) s ∧ Finish.Matches out s.mem res

/-- The last launch of a profile with two corrections. The product modulo
the second prime arrives one workspace stride after the first. -/
def PublishPair (b w : ℕ) (draw work out : Buffer) (P M : Mem) (res : Output w)
    (lo hi : Buffer) (N : Mem) : Prop :=
  ∀ heap : List Alloc, Finish.Placement b w draw work out heap →
    let start := (Finish.machine b w draw work out heap).init
    lo.Feeds N work start 4 (136*1024) 0 0 →
    hi.Feeds N work start 4 (136*1024) 0 (pitch b w) →
    draw.Feeds P draw start 8 (136*1024) 0 0 →
    out.Feeds M out start 8 (w*1024) 139264 139264 →
    out.Feeds M out start 4 1 (ap w) (ap w) →
    ∃ s, Result (Finish.machine b w draw work out heap) s ∧ Finish.Matches out s.mem res

/-- The forward transform, the transposed product and the inverse
transform over the main prime alone, then the last launch. -/
def Single (b w : ℕ) (draw work out : Buffer) (t : Secret w) (res : Output w)
    (P M : Mem) : Prop :=
  ∀ fwd : Ntt.Batch w, fwd.Ready true mainTable →
    work.Feeds M fwd.ports.src (fwd.start true) 4 (w*1024) (2*pitch b w) 0 →
    ∃ z, Result (Ntt.machine w 1 fwd.packed fwd.heap true) z ∧
      ∀ v : Product.Vector 136 w, v.Ready → v.op = .transpose →
        SecretWords (v.left.buf 0) v.job.prog.init mainTable t →
        fwd.ports.dst.Feeds z.mem (v.right.buf 0) v.job.prog.init 4 (w*1024) 0 0 →
        Maximum.Executes v.job.prog v.job.visible
          (fun y => v.Restore (Publish b w draw work out P M res) y.mem)

/-- The same three grids over both primes, then the last launch. -/
def Double (b w : ℕ) (draw work out : Buffer) (t : Secret w) (res : Output w)
    (P M : Mem) : Prop :=
  ∀ fwd : Ntt.Pair w, fwd.Ready true →
    work.Feeds M fwd.lo.src (fwd.start true) 4 (w*1024) (2*pitch b w) 0 →
    work.Feeds M fwd.hi.src (fwd.start true) 4 (w*1024) (3*pitch b w) 0 →
    ∃ z, Result (Ntt.machine w 2 fwd.packed fwd.heap true) z ∧
      ∀ v : Product.Batch 136 w 1 2, v.Ready →
        v.op = .transpose → v.opR = .direct → v.acc = false →
        SecretWords (v.left.buf 0) v.job.prog.init mainTable t →
        SecretWords (v.left.buf 1) v.job.prog.init auxTable t →
        fwd.lo.dst.Feeds z.mem (v.right.buf 0) v.job.prog.init 4 (w*1024) 0 0 →
        fwd.hi.dst.Feeds z.mem (v.right.buf 1) v.job.prog.init 4 (w*1024) 0 0 →
        Maximum.Executes v.job.prog v.job.visible (fun y =>
          ∀ inv : Ntt.Pair 136, inv.Ready false →
            (v.dst.buf 0).Feeds y.mem inv.lo.src (inv.start false) 4 (136*1024) 0 0 →
            (v.dst.buf 1).Feeds y.mem inv.hi.src (inv.start false) 4 (136*1024) 0 0 →
            ∃ s, Result (Ntt.machine 136 2 inv.packed inv.heap false) s ∧
              PublishPair b w draw work out P M res inv.lo.dst inv.hi.dst s.mem)

/-- The launches after the gadget sampler, with the number of limbs
selected by `Recovery.corrections` as in the host controller. -/
def Correct (b w : ℕ) (draw work out : Buffer) (t : Secret w) (res : Output w)
    (P M : Mem) : Prop :=
  (Recovery.corrections b w = 1 → Single b w draw work out t res P M) ∧
  (Recovery.corrections b w ≠ 1 → Double b w draw work out t res P M)

variable {b w : ℕ} {draw work out : Buffer} {P M : Mem} {t : Secret w}
  {x : Generated.Coordinates w} {ds : Option (Finish.Digits w)}

/-- The word stored by the gadget launch is the canonical residue of a digit. -/
private theorem residue (q : ℕ) [NeZero q] (z : Finish.Digits w) (j : Fin w) (i : Fin 1024) :
    (z (Fintype.equivFin _ (j,i)) % q).toNat =
      ((readMod (ι := Fin w) (N := 1024) q z j).coeffs i).val := by
  change _ = ((z (Fintype.equivFin _ (j,i)) : ZMod q)).val
  rw [← Int.toNat_natCast ((z (Fintype.equivFin _ (j,i)) : ZMod q)).val,ZMod.val_intCast]

/-- The restored spectrum of the transposed product is the correction. -/
private theorem restored {q : ℕ} [Fact q.Prime] (tab : Table q) (z : Finish.Digits w)
    (r : Fin 136) :
    tab.restore (fun k => Table.inner (fun u => secretSlot t tab u r k)
      (fun u => tab.transform (readMod (ι := Fin w) (N := 1024) q z u) k) 0) =
    tab.combine (fun j => reduce 1024 q (t j r)) (readMod (ι := Fin w) (N := 1024) q z) 0 := by
  unfold Table.combine
  apply congrArg tab.restore
  funext k
  rw [tab.transform_at 0,map_zero]
  rfl

theorem single (reply : Reply b w draw work out P M x ds) (one : Recovery.corrections b w = 1) :
    Single b w draw work out t
      (Layout.encode (ds.map fun d => x + Recovery.outputCorrection b t d)) P M := by
  obtain ⟨hp,status,low,z,good,main,-⟩ := reply
  let v := readMod (ι := Fin w) (N := 1024) 2013265921 z
  intro fwd ready carry
  have loaded (j : Fin w) (i : Fin 1024) :
      fwd.ports.src.initialized (fwd.start true) 4 (j.val*1024+i.val) ((v j).coeffs i).val := by
    have bound := Nat.mul_le_mul_right 1024 (show j.val+1 ≤ w from j.isLt)
    apply carry.tail (by have := i.isLt; omega)
    rw [← residue]
    exact main j i
  obtain ⟨r,run,slots,-⟩ := Ntt.Batch.forward ready v loaded
  refine ⟨r,run,?_⟩
  intro m ok op key link
  let mat := fun (i : Fin 136) (j : Fin w) => reduce 1024 2013265921 (t j i)
  have kernel := Product.Vector.convolve ok mat v (fun i j k => by
    rw [op,Product.index_transpose]
    exact key j i k) (fun j k => by
    have bound := Nat.mul_le_mul_right 1024 (show j.val+1 ≤ w from j.isLt)
    exact link.atZero (by have := k.isLt; omega) (slots j k))
  apply kernel.map
  intro y restored
  apply restored.map
  intro dst N rows heap admissible start products fed kept flag
  exact Finish.assemble (t := t) admissible (fun i k => fed.atZero (by omega) (hp i k))
    (fun i k => products.atZero (by omega) (rows i k)) (fun hc => absurd one hc) good
    status low kept flag

theorem double (reply : Reply b w draw work out P M x ds) (both : Recovery.corrections b w ≠ 1) :
    Double b w draw work out t
      (Layout.encode (ds.map fun d => x + Recovery.outputCorrection b t d)) P M := by
  obtain ⟨hp,status,low,z,good,main,aux⟩ := reply
  have aux := aux both
  let v₀ := readMod (ι := Fin w) (N := 1024) 2013265921 z
  let v₁ := readMod (ι := Fin w) (N := 1024) 1811939329 z
  have row (j : Fin w) (i : Fin 1024) : j.val*1024+i.val < w*1024 := by
    have bound := Nat.mul_le_mul_right 1024 (show j.val+1 ≤ w from j.isLt)
    have := i.isLt
    omega
  intro fwd ready lo hi
  obtain ⟨r,run,slo,shi⟩ := Ntt.Pair.forward ready v₀ v₁
    (fun j i => lo.tail (row j i) (by rw [← residue]; exact main j i))
    (fun j i => hi.tail (row j i) (by rw [← residue]; exact aux j i))
  refine ⟨r,run,?_⟩
  intro m ok op opR acc key₀ key₁ link₀ link₁
  refine (m.pair ok (fun i u k => secretSlot t mainTable u i k)
    (fun i u k => secretSlot t auxTable u i k)
    (fun u _ k => mainTable.transform (v₀ u) k) (fun u _ k => auxTable.transform (v₁ u) k)
    (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun i u k => ?_) (fun i u k => ?_) (fun u c k => ?_) (fun u c k => ?_)
    (fun on => ?_) (fun on => ?_)).map ?_
  · rw [op,Product.index_transpose]
    exact key₀ u i k
  · rw [op,Product.index_transpose]
    exact key₁ u i k
  · rw [opR,Product.index_direct,show c.val = 0 by omega]
    simpa using link₀.atZero (row u k) (slo u k)
  · rw [opR,Product.index_direct,show c.val = 0 by omega]
    simpa using link₁.atZero (row u k) (shi u k)
  · rw [acc] at on
    cases on
  · rw [acc] at on
    cases on
  rintro y ⟨plo,phi⟩ inv ready feedLo feedHi
  simp only [acc,Bool.false_eq_true,↓reduceIte] at plo phi
  obtain ⟨s,done,outLo,outHi⟩ := inv.inverse ready
    (fun i k => Table.inner (fun u => secretSlot t mainTable u i k)
      (fun u => mainTable.transform (v₀ u) k) 0)
    (fun i k => Table.inner (fun u => secretSlot t auxTable u i k)
      (fun u => auxTable.transform (v₁ u) k) 0)
    (fun i k => feedLo.atZero (by have := i.isLt; have := k.isLt; omega)
      (by simpa using plo i 0 k))
    (fun i k => feedHi.atZero (by have := i.isLt; have := k.isLt; omega)
      (by simpa using phi i 0 k))
  refine ⟨s,done,?_⟩
  intro heap admissible start products residues fed kept flag
  refine Finish.assemble (t := t) admissible (fun i k => fed.atZero (by omega) (hp i k))
    (fun i k => ?_) (fun _ i k => ?_) good status low kept flag
  · have value := products.atZero (i := i.val*1024+k.val) (by omega) (outLo i k)
    rw [restored] at value
    exact value
  · have value := outHi i k
    rw [restored,← Nat.zero_add (i.val*1024+k.val)] at value
    exact residues.read (by omega) value

/-- After any reply of the gadget launch, the remaining launches publish
the status and the signed preimage of the profile, or clear the output. -/
theorem correction (reply : Reply b w draw work out P M x ds) :
    Correct b w draw work out t
      (Layout.encode (ds.map fun d => x + Recovery.outputCorrection b t d)) P M :=
  ⟨single reply,double reply⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Correction
