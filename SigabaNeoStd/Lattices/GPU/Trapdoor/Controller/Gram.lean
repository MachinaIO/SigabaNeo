import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Pairs

/-! # Gram matrix formation and the one-limb workspace alias -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


abbrev limbs (s : Shape) := 1+s.wideGram.toNat
def forward (s : Shape) :=
  smallTransform s .key true (s.width*s.m) 2 (secret s .key) (secret s .key)
def gramProduct (s : Shape) :=
  signed s (limbs s) (secret s .key) (secret s .key) (gram s .key)
    s.width s.m s.width .conjugate true
def inverseDst (s : Shape) :=
  if s.wideGram then gram s .key else fun _ : ℕ => gram s .key 1
def inverse (s : Shape) :=
  smallTransform s .key false (s.width*s.width) (limbs s) (gram s .key) (inverseDst s)
def restore (s : Shape) :=
  smallTransform s .key true (s.width*s.width) (limbs s) (gram s .key) (gram s .key)
    (!s.wideGram).toNat

variable {s : Shape} {u : Buffers}

theorem secret_apart (s : Shape) :
    s.secret 0+4*s.n*(s.width*s.m) = s.secret 1 := by
  rw [secret_eq s 1,Nat.mul_one]

theorem gram_apart (s : Shape) :
    s.gram 0+4*s.n*(s.width*s.width) = s.gram 1 := by
  rw [gram_eq,gram_eq s 1,Nat.mul_one,Nat.mul_zero,Nat.add_zero]

theorem within_gram (s : Shape) (z : ℕ) : s.gram 0 ≤ s.gram z := by
  rw [gram_eq,gram_eq s z]
  omega

theorem forward_valid (h : Setup s .key u) : (forward s).Valid u := by
  refine in_place h (Nat.mul_pos h.shape.width_pos h.shape.m_range.1)
    (by decide) (fun _ hz => h.secretWindow hz) ?_ (fun _ _ => rfl) (secret_apart s).le
  exact fun _ _ => .inr (by simp only [secret,Shape.secret]; omega)

theorem gram_valid (h : Setup s .key u) : (gramProduct s).Valid u := by
  have cnt : limbs s ≤ 2 := s.limbs_range.2
  have hw : 0 < s.width ∧ s.width < 2^32 :=
    ⟨h.shape.width_pos,h.shape.width_le.trans_lt (by decide)⟩
  refine signed_valid h cnt hw h.shape.m_range hw (fun _ hz => h.secretWindow (hz.trans_le cnt))
    ?_ (fun _ hz => h.gramWindow (hz.trans_le cnt)) ?_ (fun _ _ => rfl)
    (gram_apart s).le ?_ ?_ ?_
  · intro z hz
    rw [Nat.mul_comm s.m]
    exact h.secretWindow (hz.trans_le cnt)
  · intro _ _ e; contradiction
  · exact fun z _ _ ht => .inr (.inr ((secret_end s (ht.trans_le cnt)).trans (within_gram s z)))
  · intro z _ t ht
    rw [Nat.mul_comm s.m]
    exact .inr (.inr ((secret_end s (ht.trans_le cnt)).trans (within_gram s z)))
  · intro _ _ _ _ e; contradiction

theorem inverse_valid (h : Setup s .key u) : (inverse s).Valid u := by
  have pos := Nat.mul_pos h.shape.width_pos h.shape.width_pos
  have lo (z : ℕ) : s.row ≤ (gram s .key z).start := by
    simp only [gram,Shape.gram]; omega
  unfold inverse inverseDst
  split
  · refine in_place h pos ?_ (fun _ hz => h.gramWindow hz) (fun z _ => .inr (lo z))
      (fun _ _ => rfl) (gram_apart s).le
    rw [Nat.zero_add]; exact s.limbs_range
  · rename_i no
    rw [limbs,Bool.eq_false_iff.mpr no]
    refine small_valid h pos (show 0 < 1 ∧ 0+1 ≤ 2 by decide)
      (fun z hz => h.gramWindow (by change z < 1 at hz; omega))
      (fun _ _ => h.gramWindow (by decide)) (fun _ _ => .inr (lo 1))
      (fun _ _ => rfl) ?_ ?_
    · intro z hz l hl ne; change z < 1 at hz; change l < 1 at hl; omega
    · intro _ _ j hj
      change j < 1 at hj
      obtain rfl : j = 0 := by omega
      exact .inr (.inr (.inr (gram_apart s).le))

theorem restore_valid (h : Setup s .key u) : (restore s).Valid u := by
  refine in_place h (Nat.mul_pos h.shape.width_pos h.shape.width_pos) ?_
    (fun _ hz => h.gramWindow hz) ?_ (fun _ _ => rfl) (gram_apart s).le
  · unfold limbs
    cases s.wideGram <;> decide
  · exact fun _ _ => .inr (by simp only [gram,Shape.gram]; omega)

theorem inverse_ptr (u : Buffers) (s : Shape) :
    nativePair u (inverseDst s) =
      if s.wideGram then Launch.gram s (u.addresses .key)
      else fun _ => Launch.gram s (u.addresses .key) 1 := by
  unfold inverseDst; split <;> rfl

theorem gram_run (h : Setup s .key u) (B : Bank) :
    Runs u KeyOp.artifact
      (Launch.multiply s KeyOp.common (limbs s) (Launch.secret s (u.addresses .key))
        (Launch.secret s (u.addresses .key)) (Launch.gram s (u.addresses .key))
        s.width s.m s.width .conjugate true)
      B ((gramProduct s).apply u B) :=
  signed_runs h.shape (gram_valid h) s.limbs_range B KeyOp.common KeyOp.artifact (fun _ => rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key
