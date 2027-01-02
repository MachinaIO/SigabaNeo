import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Scratch

/-! # The adjoint, Gram and transposed products on both scratch planes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

open Shape (planes)

def adjoint (s : Shape) :=
  signed s 2 (secret s .sample) (left s) (right s) s.width s.m s.components
    .conjugate false (some (bottom s))

def iterateGram (s : Shape) :=
  signed s 2 (gram s .sample) (left s) (right s) s.width s.width planes

def correct (s : Shape) :=
  signed s s.corrections (secret s .sample) (right s) (left s) s.m s.width 1 .transpose

theorem scratch_separate (hi : i < 2) (le : n ≤ s.stride) (j : ℕ) :
    (Area.left s i).start+4*s.n*n ≤ (Area.right s j).start :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans (left_right s hi j)

theorem adjoint_valid (h : Setup s .sample u) : (adjoint s).Valid u := by
  have hn : s.m*s.components ≤ s.stride :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right s.m s.width)).trans (components s)
  have hc := s.components_range
  refine signed_valid h (by decide) (width_range h.shape) h.shape.m_range ⟨hc.1,by omega⟩
    (fun _ hz => h.secretWindow hz) (fun _ hz => h.leftWindow hz hn)
    (fun _ hz => h.rightWindow hz (with_extra s)) (fun _ hz _ => h.bottomWindow hz)
    (fun _ _ => rfl) (right_gap (with_extra s))
    (fun _ _ _ _ => .inl (show 3 ≠ 7 by decide))
    (fun z _ _ ht => .inr (.inr (scratch_separate ht hn z))) ?_
  intro z _ t ht _
  refine .inr (.inr ?_)
  change (left s t).start+4*s.components*s.m*s.n+4*s.n*(s.width*s.components) ≤
    (right s z).start
  rw [show (left s t).start+4*s.components*s.m*s.n+4*s.n*(s.width*s.components) =
    (left s t).start+4*s.n*(s.dim*s.components) by unfold Shape.dim; ring]
  exact scratch_separate ht (components s) z

theorem gram_valid (h : Setup s .sample u) : (iterateGram s).Valid u := by
  have hw := width_range h.shape
  refine signed_valid h (by decide) hw hw (by decide)
    (fun _ hz => h.gramWindow hz) (fun _ hz => h.leftWindow hz (with_planes s))
    (fun _ hz => h.rightWindow hz (with_planes s)) ?_ (fun _ _ => rfl)
    (right_gap (with_planes s)) (fun _ _ _ _ => .inl (show 3 ≠ 7 by decide))
    (fun z _ _ ht => .inr (.inr (scratch_separate ht (with_planes s) z))) ?_
  · intro _ _ e; contradiction
  · intro _ _ _ _ e; contradiction

theorem correct_valid (h : Setup s .sample u) : (correct s).Valid u := by
  have cnt := s.corrections_range.2
  have le : s.m*1 ≤ s.stride := by rw [Nat.mul_one]; exact columns s
  have hw : s.width*1 ≤ s.stride := by
    rw [Nat.mul_one]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < planes)).trans (with_planes s)
  refine signed_valid h cnt h.shape.m_range (width_range h.shape) (by decide) ?_
    (fun _ hz => h.rightWindow (hz.trans_le cnt) hw) (fun _ hz => h.leftWindow (hz.trans_le cnt) le)
    ?_ (fun _ _ => rfl) (left_gap le)
    (fun _ _ _ _ => .inl (show 3 ≠ 7 by decide))
    (fun _ hz t _ => .inr (.inl (scratch_separate (hz.trans_le cnt) le t))) ?_
  · intro _ hz
    rw [Nat.mul_comm s.m]
    exact h.secretWindow (hz.trans_le cnt)
  · intro _ _ e; contradiction
  · intro _ _ _ _ e; contradiction

theorem adjoint_run (h : Setup s .sample u) (B : Bank) :
    Runs u SampleOp.artifact
      (Launch.multiply s SampleOp.common 2 (Launch.secret s (u.addresses .sample))
        (Launch.left s (u.addresses .sample)) (Launch.right s (u.addresses .sample))
        s.width s.m s.components .conjugate false
        (some fun j => Launch.left s (u.addresses .sample) j+4*s.components*s.m*s.n))
      B ((adjoint s).apply u B) := by
  have p := signed_runs h.shape (adjoint_valid h) (by decide) B
    SampleOp.common SampleOp.artifact (fun _ => rfl)
  rw [left_ptr,right_ptr,Option.map_some,bottom_ptr] at p
  exact p

theorem gram_run (h : Setup s .sample u) (B : Bank) :
    Runs u SampleOp.artifact
      (Launch.multiply s SampleOp.common 2 (Launch.gram s (u.addresses .sample))
        (Launch.left s (u.addresses .sample)) (Launch.right s (u.addresses .sample))
        s.width s.width planes)
      B ((iterateGram s).apply u B) := by
  have p := signed_runs h.shape (gram_valid h) (by decide) B
    SampleOp.common SampleOp.artifact (fun _ => rfl)
  rw [left_ptr,right_ptr] at p
  exact p

theorem correct_run (h : Setup s .sample u) (B : Bank) :
    Runs u SampleOp.artifact
      (Launch.multiply s SampleOp.common s.corrections (Launch.secret s (u.addresses .sample))
        (Launch.right s (u.addresses .sample)) (Launch.left s (u.addresses .sample))
        s.m s.width 1 .transpose)
      B ((correct s).apply u B) := by
  have p := signed_runs h.shape (correct_valid h) s.corrections_range B
    SampleOp.common SampleOp.artifact (fun _ => rfl)
  rw [left_ptr,right_ptr] at p
  exact p

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
