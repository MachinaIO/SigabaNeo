import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Convolution
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FinishRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Preimage

/-!
# The five decoded launches of the online sampler

Each continuation is quantified over the admissible placements of
the next launch. It consumes the bytes produced by the preceding
grids, including the in-place transforms and the lower signed rows
that survive until the final store.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Gadget.Entry (Params)

noncomputable section

abbrev Output := Layout.Output ((136+31)*1024)

/-- The inverse product arrives at the front of the workspace. The
stored proposal, status and lower block remain live across the grids. -/
def Publish (p : Params) (M : Mem) (out : Output) (src : Buffer) (N : Mem) : Prop :=
  ∀ heap : List Alloc, Finish.Placement 2 31 p.draw p.work p.out heap →
    let start := (Finish.machine 2 31 p.draw p.work p.out heap).init
    src.Feeds N p.work start 4 (136*1024) 0 0 →
    p.draw.Feeds (Gadget.Entry.machine p).init p.draw start 8 (136*1024) 0 0 →
    p.out.Feeds M p.out start 8 (31*1024) 139264 139264 →
    p.out.Feeds M p.out start 4 1 342016 342016 →
    ∃ s, Result (Finish.machine 2 31 p.draw p.work p.out heap) s ∧ Finish.Matches p.out s.mem out

def Correct (p : Params) (t : Secret 31) (out : Output) (M : Mem) : Prop :=
  ∀ fwd : Ntt.Batch 31, fwd.Ready true mainTable →
    p.work.Feeds M fwd.ports.src (fwd.start true) 4 (31*1024) Gadget.Post.first 0 →
    ∃ z, Result (Ntt.machine 31 1 fwd.packed fwd.heap true) z ∧
      ∀ b : Product.Vector 136 31, b.Ready → b.op = .transpose →
        SecretWords (b.left.buf 0) b.job.prog.init mainTable t →
        fwd.ports.dst.Feeds z.mem (b.right.buf 0) b.job.prog.init 4 (31*1024) 0 0 →
        Maximum.Executes b.job.prog b.job.visible (fun y => b.Restore (Publish p M out) y.mem)

def Executes (p : Params) (t : Secret 31) (out : Output) : Prop :=
  ∃ W : WriteSet, (∀ l, W l → Gadget.writable p l) ∧
    Maximum.Executes (Gadget.Entry.machine p) W (fun y => Correct p t out y.mem)

theorem decoded :
    decodeEntry gadgetArt = some gadget_kernel ∧
    decodeEntry ntt_forwardArt = some ntt_forward_kernel ∧
    decodeEntry raw_matrix_mulArt = some raw_matrix_mul_kernel ∧
    decodeEntry ntt_inverseArt = some ntt_inverse_kernel ∧
    decodeEntry finishArt = some finish_kernel :=
  ⟨gadget_ptx_decoded,ntt_forward_ptx_decoded,raw_matrix_mul_ptx_decoded,
    ntt_inverse_ptx_decoded,finish_ptx_decoded⟩

variable {p : Params} {pub : Public 31} {t : Secret 31} {x : Generated.Coordinates 31}
  {u : Target} {ds : Option (Finish.Digits 31)} {s : State (Gadget.Entry.Id p)}
  {a : Gadget.Values} {f : Compiled.Tape}

theorem correction (proposal : Finish.Proposal p.draw (Gadget.Entry.machine p).init x)
    (reply : Gadget.Reply p x ds s) :
    Correct p t (Layout.encode (ds.map fun d => x + Recovery.outputCorrection 2 t d)) s.mem := by
  obtain ⟨status,low,z,good,digits⟩ := reply
  let v := readMod (ι := Fin 31) (N := 1024) 2013265921 z
  intro fwd ready carry
  have loaded (j : Fin 31) (i : Fin 1024) :
      fwd.ports.src.initialized (fwd.start true) 4 (j.val*1024+i.val) ((v j).coeffs i).val := by
    apply carry.tail (by omega)
    change p.work.initialized s.mem 4 _ ((z (Gates.coord j i) : ZMod 2013265921).val)
    rw [← Int.toNat_natCast ((z (Gates.coord j i) : ZMod 2013265921).val),ZMod.val_intCast,
      show Gadget.Post.first+(j.val*1024+i.val) = Gadget.Post.first+i.val+1024*j.val by omega]
    exact digits j i
  obtain ⟨r,run,slots,-⟩ := Ntt.Batch.forward ready v loaded
  refine ⟨r,run,?_⟩
  intro b ok op key link
  let mat := fun (i : Fin 136) (j : Fin 31) => Gates.keyLimb 2013265921 t (j,i)
  have kernel := Product.Vector.convolve ok mat v (fun i j k => by
    rw [op,Product.index_transpose]
    exact key j i k) (fun j k => link.atZero (by omega) (slots j k))
  apply kernel.map
  intro y restored
  apply restored.map
  intro dst N rows heap admissible start products draw kept flag
  refine Finish.assemble (t := t) admissible (fun i k => draw.atZero (by omega) (proposal i k))
    (fun i k => products.atZero (by omega) (rows i k)) (fun hc => absurd (by decide) hc) good
    ((Gadget.Status.status_has _ _).mp status) low kept flag

theorem run (gen : Generated 2 pub t) (h : Gadget.Ready p f a)
    (o : Gadget.Operands a pub u x) (hp : Finish.Proposal p.draw (Gadget.Entry.machine p).init x) :
    Executes p t (Layout.encode (Run.finish gen u x (Gadget.Column.online f))) := by
  obtain ⟨W,wr,go⟩ := Gadget.answer gen h o
  exact ⟨W,wr,go.map fun _ ans => correction hp ans⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
