import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Uniform

/-!
# The key stored by uniform_kernel is generated on every tape

The kernel fills every coefficient word even when a rejection window is
exhausted: the candidate of a failed window is zero, which the secret
branch then shifts to -2. The stored words are therefore always those of a
key accepted by key generation on some tape, whose windows hold the stored
candidates in their first word. The status word alone tells whether this
key is the one produced by the supplied tape.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section
variable {b w : ℕ} {key coins : Buffer} {heap : List Alloc} {v : ByteArray} {M : Mem}

/-- A candidate in range is accepted from the first word of its window. -/
theorem first_accept {q : ℕ} [NeZero q] (hq : q ≤ 2^64/q*q) (k : ℕ) (x : Fin q) :
    Algo.Rejection.first (2^64) q (k+1)
      (fun _ => ⟨x.val,x.isLt.trans_le (hq.trans (Nat.div_mul_le_self _ _))⟩) = some x := by
  rw [Algo.Rejection.first,ite_eq_left (x.isLt.trans_le hq)]
  exact congrArg some (Fin.ext (Nat.mod_eq_of_lt x.isLt))

/-- A key tape whose every window holds the stored candidate in its first word. -/
def witness (w : ℕ) (v : ByteArray) : KeyTape 1024 136 w 5 3 :=
  (fun i _ => ⟨(result (leftDraw w v i)).val,
      (result (leftDraw w v i)).isLt.trans (by decide)⟩,
    fun i _ => ⟨(result (shortDraw w v i)).val,
      (result (shortDraw w v i)).isLt.trans (by decide)⟩)

theorem witness_keyGen (hw : w ≤ 60) (v : ByteArray) :
    keyGen b (witness w v) = some (drawn b w v) := by
  have l (i : LeftIndex) : Algo.Rejection.first (2^64) 2013265921 5 ((witness w v).1 i) =
      some (result (leftDraw w v i)) := first_accept (by decide) 4 _
  have s (i : SecretIndex w) : Algo.Rejection.first (2^64) 5 3 ((witness w v).2 i) =
      some (result (shortDraw w v i)) := first_accept (by decide) 2 _
  rw [drawn,Transform.readKey_eq b hw]
  unfold keyGen trapGenWords Trapdoor.MP12.draw
  simp only [l,s,collect_some]
  rfl

/-- The stored key is a generated key even after a shortage of tape words. -/
theorem drawn_generated (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (v : ByteArray) :
    Generated b (drawn b w v).1 (drawn b w v).2 :=
  ⟨hb,hc,hw,witness w v,witness_keyGen hw v⟩

/-- The words filled by `uniform_kernel` always hold a generated key. The
status word is zero exactly when this key is the output of key generation
on the supplied tape, and one exactly when key generation fails. -/
theorem generated (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (h : fills w key (inputWords v) M) :
    ∃ (pub : Public w) (t : Secret w), Generated b pub t ∧ Payload key M pub t ∧
      ((Layout.trapGen b w v = some (pub,t) ∧ key.initialized M 4 (flagIndex w) 0) ∨
        (Layout.trapGen b w v = none ∧ key.initialized M 4 (flagIndex w) 1)) := by
  refine ⟨_,_,drawn_generated hb hc hw v,drawnPayload hw h,?_⟩
  rcases limit_cases (w := w) (inputWords v) with e|e
  · exact .inl ⟨trapGen_some e,e ▸ h.1⟩
  · exact .inr ⟨trapGen_none (w := w) (b := b) (by omega),e ▸ h.1⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
