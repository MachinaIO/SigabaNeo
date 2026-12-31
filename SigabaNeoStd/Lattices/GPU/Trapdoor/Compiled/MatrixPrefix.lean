import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBarrierLaunch

/-!
# A thread of the raw product launch up to the barrier

From the launch every thread reads the scalar arguments and the modulus of its
limb, adds the terms of its residue class modulo four, reduces the sum and stores
the residue in its own word of the shared array of its block. It then stands at
the barrier of line 1287. The factors come from the operands of the job, and the
only write is the word that the thread owns.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Roots (modulus)
open Transform

variable {b : Job} {v : Values} {M : Mem}

/-! ## The factors of a thread -/

/-- Every word of the left row of a thread is a residue of the prime of its limb. -/
theorem Input.xlt (h : b.Input v) (t : b.ThreadId) (j : Fin b.inner) :
    b.xs v (limb t) (row t) (word t) j < prime (limb t) :=
  (h.x _ (limb_lt t) _ (row_lt t h.cols_pos) _ j.isLt _ (word_lt t)).1

/-- Every word of the right column of a thread is a residue of the prime of its limb. -/
theorem Input.ylt (h : b.Input v) (t : b.ThreadId) (j : Fin b.inner) :
    b.ys v (limb t) (col t) (word t) j < prime (limb t) :=
  (h.y _ (limb_lt t) _ j.isLt _ (col_lt t h.cols_pos) _ (word_lt t)).1

/-- The scalar arguments are inputs of the launch. -/
theorem read_args (b : Job) (n : String) (j : ℕ) : b.read (.byte n none j) := .inl trivial

/-- The views and the words that the loop of a thread loads. -/
theorem Input.factors (h : b.Input v) (t : b.ThreadId) :
    Factors (b.prog.env t) b.read b.prog.init (auxiliary (limb t)) b.inner b.cols (row t) (col t)
      (limb t) (word t) (b.xs v (limb t) (row t) (word t)) (b.ys v (limb t) (col t) (word t)) where
  inner_le := h.inner_le
  cols_lt := h.cols_lt
  col_lt := col_lt t h.cols_pos
  bottom := (Nat.mul_le_mul_right b.inner (row_lt t h.cols_pos)).trans h.leftSize
  rightSize := h.rightSize
  limb_lt := (limb_lt t).trans_le h.count_le
  word_lt := word_lt t
  xlt := h.xlt t
  ylt := h.ylt t
  data := by
    have hz := limb_lt t
    have hz' : limb t < 16 := by have := h.count_le; omega
    obtain ⟨fitL,baseL,packL⟩ := h.left _ hz
    obtain ⟨fitR,baseR,packR⟩ := h.right _ hz
    refine ⟨b.left.view b.rows b.inner b.lhs (limb t),b.right.view b.inner b.cols b.rhs (limb t),
      reads_left b.read_args t hz' (fun _ _ => rfl) packL,
      reads_right b.read_args t hz' (fun _ _ => rfl) packR,fun j => ⟨?_,?_⟩⟩
    · exact genericLoad fitL h.admit baseL b.lhs ⟨row t,row_lt t h.cols_pos⟩ j
        ⟨word t,word_lt t⟩ t
        (fun l f => .inr ⟨_,hz,.inl ⟨_,index_lt b.lhs ⟨row t,row_lt t h.cols_pos⟩ j
          ⟨word t,word_lt t⟩,f⟩⟩)
        (h.x _ hz _ (row_lt t h.cols_pos) _ j.isLt _ (word_lt t)).2
    · exact genericLoad fitR h.admit baseR b.rhs j ⟨col t,col_lt t h.cols_pos⟩
        ⟨word t,word_lt t⟩ t
        (fun l f => .inr ⟨_,hz,.inr ⟨_,index_lt b.rhs j ⟨col t,col_lt t h.cols_pos⟩
          ⟨word t,word_lt t⟩,f⟩⟩)
        (h.y _ hz _ j.isLt _ (col_lt t h.cols_pos) _ (word_lt t)).2

/-- The residue that a thread publishes is below the prime of its limb. -/
theorem Input.partial_lt (h : b.Input v) (t : b.ThreadId) :
    b.partialFor v t < prime (limb t) :=
  slice_lt (auxiliary (limb t)) h.inner_le (h.xlt t) (h.ylt t) (term t)

/-! ## From the launch to the barrier -/

/-- A thread runs from the launch to the barrier. It reads the arguments and the
factors, and it writes its partial sum to its own shared word. -/
theorem Input.prefix (h : b.Input v) (t : b.ThreadId)
    (slot : Holds t.1.val (term t) (lane t) (b.partialFor v t) M) :
    Choice.Path b.prog t b.read b.prog.init M (b.waiting v t) (b.prog.env t).start (owned t) := by
  have hc : (b.prog.env t).code = raw_matrix_mul_kernel.body := code t
  have hw : (b.prog.env t).window = 0 := window t
  have hx : b.partialFor v t < 2^64 :=
    (h.partial_lt t).trans ((Roots.modulus_lt _).trans (by decide))
  obtain ⟨a,la,ha⟩ := header_run (N := M) h.admit t h.cols_pos
    (h.inner_le.trans_lt (by decide)) h.cols_lt (h.count_le.trans (by decide))
    (h.modulus _ (limb_lt t))
  refine .before (Spec.inputs la fun _ r => .inl r) ?_
  refine (partialSum (N := M) hc hw (h.factors t) (term_lt t) ha).thenDo fun z hz => ?_
  obtain ⟨y,ly,hy⟩ := publish (N := M) hc hw (term_lt t) (lane_lt t) (row_lt t h.cols_pos)
    (word_lt t) hx (wordsLoad b.read_args t) (rowsLoad b.read_args t h.rows_lt)
    (slot.publish t hx) hz
  exact .plain ly hy

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
