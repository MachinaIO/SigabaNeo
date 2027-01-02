import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Pairs

/-! # Shared transform bounds for the three phases of preimage sampling -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

variable {cnt : ℕ} {f : Bool}

theorem left_ptr (s : Shape) (u : Buffers) :
    nativePair u (left s) = Launch.left s (u.addresses .sample) :=
  funext fun _ => (Nat.add_assoc ..).symm

theorem right_ptr (s : Shape) (u : Buffers) :
    nativePair u (right s) = Launch.right s (u.addresses .sample) :=
  funext fun _ => (Nat.add_assoc ..).symm

theorem bottom_ptr (s : Shape) (u : Buffers) :
    nativePair u (bottom s) =
      fun j => Launch.left s (u.addresses .sample) j+4*s.components*s.m*s.n := by
  rw [← left_ptr]
  exact funext fun _ => (Nat.add_assoc ..).symm

theorem left_gap (le : n ≤ s.stride) :
    (left s 0).start+4*s.n*n ≤ (left s 1).start := by
  have := Nat.mul_le_mul_left (4*s.n) le
  simp only [left,work_start,Nat.zero_mul,Nat.one_mul]; omega

theorem right_gap (le : n ≤ s.stride) :
    (right s 0).start+4*s.n*n ≤ (right s 1).start := by
  have := Nat.mul_le_mul_left (4*s.n) le
  simp only [right,Shape.right,work_start,Nat.add_mul,Nat.zero_mul,Nat.one_mul]; omega

theorem width_range (h : s.Valid) : 0 < s.width ∧ s.width < 2^32 :=
  ⟨h.width_pos,h.width_le.trans_lt (by decide)⟩

theorem components (s : Shape) : s.dim*s.components ≤ s.stride :=
  (Nat.mul_comm ..).le.trans (le_max_right ..)

theorem with_extra (s : Shape) : s.width*s.components ≤ s.stride :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ s.m)).trans (components s)

theorem with_planes (s : Shape) : s.width*Shape.planes ≤ s.stride :=
  (Nat.mul_comm ..).le.trans (le_max_left ..)

theorem columns (s : Shape) : s.m ≤ s.stride :=
  (Nat.le_add_right s.m s.width).trans
    ((Nat.le_mul_of_pos_right _ s.components_range.1).trans (components s))

def transformL (s : Shape) (f : Bool) (n cnt : ℕ) :=
  smallTransform s .sample f n cnt (left s) (left s)

def transformR (s : Shape) (f : Bool) (n cnt : ℕ) :=
  smallTransform s .sample f n cnt (right s) (right s)

theorem left_run (h : Setup s .sample u) (f : Bool) (hn : 0 < n) (le : n ≤ s.stride)
    (count : 0 < cnt ∧ cnt ≤ 2) (B : Bank) :
    Runs u SampleOp.artifact
      (Launch.ntt s (u.addresses .sample) SampleOp.common f n cnt
        (Launch.left s (u.addresses .sample)) (Launch.left s (u.addresses .sample)))
      B ((transformL s f n cnt).apply u B) := by
  have v : (transformL s f n cnt).Valid u :=
    in_place h hn ⟨count.1,by rw [Nat.zero_add]; exact count.2⟩
      (fun _ hz => h.leftWindow hz le) (fun _ _ => .inl (show 3 ≠ 7 by decide))
      (fun _ _ => rfl) (left_gap le)
  have run := v.sampleRuns B
  rw [transformL,small_calls,left_ptr] at run
  exact run

theorem right_run (h : Setup s .sample u) (f : Bool) (hn : 0 < n) (le : n ≤ s.stride)
    (count : 0 < cnt ∧ cnt ≤ 2) (B : Bank) :
    Runs u SampleOp.artifact
      (Launch.ntt s (u.addresses .sample) SampleOp.common f n cnt
        (Launch.right s (u.addresses .sample)) (Launch.right s (u.addresses .sample)))
      B ((transformR s f n cnt).apply u B) := by
  have v : (transformR s f n cnt).Valid u :=
    in_place h hn ⟨count.1,by rw [Nat.zero_add]; exact count.2⟩
      (fun _ hz => h.rightWindow hz le) (fun _ _ => .inl (show 3 ≠ 7 by decide))
      (fun _ _ => rfl) (right_gap le)
  have run := v.sampleRuns B
  rw [transformR,small_calls,right_ptr] at run
  exact run

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
