import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixOutput

/-!
# The lanes of the raw product launch after the barrier

Every thread of a block waits at instruction 1287 with its partial sum in the shared
array. After the barrier the threads of the terms 1, 2 and 3 leave. The thread of
term 0 adds the four partial sums of its lane, adds the word of the addend when the
launch accumulates, stores the answer in the destination and leaves.

The memory after the barrier agrees with the first memory of the launch outside the
shared array of the block, which holds the four partial sums of the lane.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-- The word that the launch stores at limb `z`, row `i`, column `j` and word `k`. -/
def answer (b : Job) (v : Values) (z i j k : ℕ) :=
  result (prime z) (b.xs v z i k) (b.ys v z j k) (if b.acc then v.v z i j k else 0)

variable {b : Job} {v : Values} {M N : Mem}

/-- The position of the output word of a thread in a direct view. -/
theorem offset_index (t : b.ThreadId) :
    index b.rows b.cols .direct (row t) (col t) (word t) = b.offset t := by
  rw [index_direct,cell_eq]
  rfl

/-- The left factors of a thread are canonical. -/
theorem Input.xs_lt (h : b.Input v) (t : b.ThreadId) (j : Fin b.inner) :
    b.xs v (limb t) (row t) (word t) j < prime (limb t) :=
  (h.x _ (limb_lt t) _ (row_lt t h.cols_pos) _ j.isLt _ (word_lt t)).1

/-- The right factors of a thread are canonical. -/
theorem Input.ys_lt (h : b.Input v) (t : b.ThreadId) (j : Fin b.inner) :
    b.ys v (limb t) (col t) (word t) j < prime (limb t) :=
  (h.y _ (limb_lt t) _ j.isLt _ (col_lt t h.cols_pos) _ (word_lt t)).1

/-- Every partial sum of a thread is canonical. -/
theorem Input.part_lt (h : b.Input v) (t : b.ThreadId) (i : ℕ) :
    b.partValue v (limb t) (row t) (col t) (word t) i < prime (limb t) :=
  slice_lt (auxiliary (limb t)) h.inner_le (h.xs_lt t) (h.ys_lt t) i

/-- After the barrier a thread of a later term leaves, and the thread of term 0
stores the answer of its word and leaves. -/
theorem Input.suffix (h : b.Input v) (t : b.ThreadId)
    (he : ∀ l, ¬allSlots t.1.val l → M l = b.prog.init l)
    (partials : ∀ i < 4, Holds t.1.val i (lane t)
      (b.partValue v (limb t) (row t) (col t) (word t) i) M)
    (out : term t = 0 → (b.dst.buf (limb t)).initialized N 4 (b.offset t)
      (b.answer v (limb t) (row t) (col t) (word t)))
    (s : Thread) (hs : b.waiting v t s) :
    ∃ z, Lane b.prog t (b.afterReads t) M N (resume s) z (b.store t) ∧
      Maximum.halt b.prog t z := by
  have hc : (b.prog.env t).code = raw_matrix_mul_kernel.body := rfl
  have hw : (b.prog.env t).window = 0 := window t
  have next : Abs (resume s) 1288 (barOut (b.partialFor v t) (prime (limb t)) (limb t) (lane t)
      (term t) (word t) (row t) (col t)) := ⟨hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩
  by_cases h0 : term t = 0
  swap
  · have none : b.store t = blank := funext fun l => propext ⟨fun a => h0 a.1,False.elim⟩
    rw [none]
    exact follow hc hw (term_lt t) h0 next
  have hp : prime (limb t) < 2^31 := Roots.modulus_lt _
  have p0 : 0 < prime (limb t) := modPositive _
  have hlimb : limb t < 2 := (limb_lt t).trans_le h.count_le
  have wide (i : ℕ) : b.partValue v (limb t) (row t) (col t) (word t) i < 2^64 :=
    (h.part_lt t i).trans (hp.trans (by decide))
  have heapM (x o : ℕ) : M (.heap x o) = b.prog.init (.heap x o) :=
    he _ fun a => a.no_heap rfl
  have paramM (n : String) (j : ℕ) : M (.byte n none j) = b.prog.init (.byte n none j) :=
    he _ fun a => a.no_param rfl
  have ro (n : String) (j : ℕ) : b.afterReads t (.byte n none j) := .inl trivial
  have slots (l : Loc) (a : allSlots t.1.val l) : b.afterReads t l := .inr (.inl a)
  rw [h0] at next
  unfold partialFor at next
  rw [h0] at next
  obtain ⟨m,lm,hm⟩ := lead (R := b.afterReads t) (M := M) (N := N) hc hw next
  -- The addend, which is zero on the path that does not accumulate.
  let add := if b.acc then v.v (limb t) (row t) (col t) (word t) else 0
  have hadd : add < prime (limb t) := by
    by_cases hacc : b.acc = true
    · rw [show add = _ from ite_eq_left hacc]
      exact (h.vadd hacc _ (limb_lt t) _ (row_lt t h.cols_pos) _ (col_lt t h.cols_pos) _
        (word_lt t)).1
    · rw [show add = _ from ite_eq_right hacc]
      exact p0
  have val : (b.partValue v (limb t) (row t) (col t) (word t) 0 +
      b.partValue v (limb t) (row t) (col t) (word t) 1 +
      b.partValue v (limb t) (row t) (col t) (word t) 2 +
      b.partValue v (limb t) (row t) (col t) (word t) 3 +
      (if b.acc then add else 0)) % prime (limb t) =
      b.answer v (limb t) (row t) (col t) (word t) := by
    by_cases hacc : b.acc = true
    · rw [ite_eq_left hacc,show add = _ from ite_eq_left hacc]
      unfold answer
      rw [ite_eq_left hacc]
      rfl
    · rw [ite_eq_right hacc]
      unfold answer
      rw [ite_eq_right hacc]
      rfl
  -- The parameter loads.
  have flagInit : Load (b.prog.env t) (fun l => ∃ n j, l = .byte n none j) b.prog.init
      (.sp .param) 1 2883584 b.acc.toNat :=
    flag (fun n j => ⟨n,j,rfl⟩) t (k := 10) (.inl rfl) rfl
      (Nat.lt_of_lt_of_le (Bool.toNat_lt _) (by decide))
  have fl : Load (b.prog.env t) (b.afterReads t) M (.sp .param) 1 2883584 b.acc.toNat :=
    flagInit.transport (by rintro _ ⟨n,j,rfl⟩; exact ro n j)
      (by rintro _ ⟨n,j,rfl⟩; exact (paramM n j).symm)
  have readDst : Reads (b.prog.env t) (b.afterReads t) M (786432+48*limb t)
      (b.dst.view b.rows b.cols .direct (limb t)) :=
    reads_dst ro t (by omega) paramM (h.dst _ (limb_lt t)).2.2
  have readAdd (hacc : b.acc = true) : Reads (b.prog.env t) (b.afterReads t) M
      (1048576+48*limb t) (b.add.view b.rows b.cols .direct (limb t)) :=
    reads_add ro t (by omega) paramM (h.add hacc _ (limb_lt t)).2.2
  -- The three partial sums of the later terms.
  have pl : Load (b.prog.env t) (b.afterReads t) M (.sp .shared) 8 (1024+8*lane t+512)
        (b.partValue v (limb t) (row t) (col t) (word t) 1) ∧
      Load (b.prog.env t) (b.afterReads t) M (.sp .shared) 8 (1024+8*lane t+1024)
        (b.partValue v (limb t) (row t) (col t) (word t) 2) ∧
      Load (b.prog.env t) (b.afterReads t) M (.sp .shared) 8 (1024+8*lane t+1536)
        (b.partValue v (limb t) (row t) (col t) (word t) 3) :=
    partials_load t (wide 1) (wide 2) (wide 3) slots (partials 1 (by decide))
      (partials 2 (by decide)) (partials 3 (by decide))
  -- The word of the addend.
  have loadAdd (hacc : b.acc = true) : Load (b.prog.env t) (b.afterReads t) M .generic 4
      ((b.add.view b.rows b.cols .direct (limb t)).atCell (row t) (col t) (word t)) add := by
    obtain ⟨fits,base,_⟩ := h.add hacc _ (limb_lt t)
    have cell := (h.vadd hacc _ (limb_lt t) _ (row_lt t h.cols_pos) _ (col_lt t h.cols_pos) _
      (word_lt t)).2
    rw [show add = _ from ite_eq_left hacc]
    refine genericLoad fits h.admit base .direct ⟨row t,row_lt t h.cols_pos⟩
      ⟨col t,col_lt t h.cols_pos⟩ ⟨word t,word_lt t⟩ t ?_ ⟨cell.1,fun j hj => ?_⟩
    · intro l f
      refine .inr (.inr ⟨hacc,h0,?_⟩)
      rw [← offset_index t]
      exact f
    · exact (heapM _ _).trans (cell.2 j hj)
  -- The store of the answer.
  have ws : b.store t = (b.dst.buf (limb t)).field 4
      (index b.rows b.cols .direct (row t) (col t) (word t)) := by
    funext l
    rw [offset_index t]
    exact propext ⟨fun a => a.2,fun a => ⟨h0,a⟩⟩
  have st : Store (b.prog.env t) N .generic 4
      ((b.dst.view b.rows b.cols .direct (limb t)).atCell (row t) (col t) (word t))
      ((b.partValue v (limb t) (row t) (col t) (word t) 0 +
        b.partValue v (limb t) (row t) (col t) (word t) 1 +
        b.partValue v (limb t) (row t) (col t) (word t) 2 +
        b.partValue v (limb t) (row t) (col t) (word t) 3 +
        (if b.acc then add else 0)) % prime (limb t)) (b.store t) := by
    obtain ⟨fits,base,_⟩ := h.dst _ (limb_lt t)
    rw [ws,val]
    refine genericStore fits h.admit base .direct ⟨row t,row_lt t h.cols_pos⟩
      ⟨col t,col_lt t h.cols_pos⟩ ⟨word t,word_lt t⟩ t ?_
    rw [show index b.rows b.cols .direct (row t) (col t) (word t) = b.offset t from
      offset_index t]
    exact out h0
  obtain ⟨y,ly,hy⟩ := output (R := b.afterReads t) (M := M) (N := N) (W := b.store t)
    (b.add.view b.rows b.cols .direct (limb t)) (b.dst.view b.rows b.cols .direct (limb t))
    b.acc hc hw hp (lane_lt t) hlimb (h.part_lt t 0) (h.part_lt t 1) (h.part_lt t 2)
    (h.part_lt t 3) hadd fl pl.1 pl.2.1 pl.2.2 readAdd loadAdd readDst st
    (hm.sub (Live.sub (by live)))
  exact ⟨y,lm.before ly,hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job
