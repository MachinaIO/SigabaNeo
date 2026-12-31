import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Preimage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLayout

/-!
# Proposal windows of the preimage bit tape

The Fixed circuit reads 128 consecutive proposal tapes before the online
tape. Proposal `i` is the window of the same little-endian words that begins
at `i * Layout.perturbWords b w`. Inside one window the white rows come
first and the three comparison words follow them.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

open SigabaNeo.Hardware SigabaNeo.Lattices.Trapdoor.MP12 SigabaNeo.Lattices.Trapdoor.MP12.Stream

noncomputable section

/-- Use the window of proposal `i` in the little-endian byte tape. -/
def proposalTape (b w : ℕ) (v : ByteArray) (i : Fin 128) : Compiled.Tape :=
  fun j => inputWords v (i.val*Layout.perturbWords b w + j)

/-- Only the online phase consumes this suffix. -/
def onlineTape (b w : ℕ) (v : ByteArray) : Compiled.Tape :=
  fun j => inputWords v (128*Layout.perturbWords b w + j)

theorem online (b w : ℕ) (v : ByteArray) :
    Layout.online b w ((onlineTape b w v).window 0 (Layout.onlineWords b w)) =
      (Layout.sample b w (Layout.words (Layout.sampleWords b w) v)).2 := by
  apply congrArg (Layout.online b w)
  funext j
  simp only [onlineTape,Compiled.Tape.window,Nat.zero_add]
  rfl

theorem proposal (b w : ℕ) (v : ByteArray) (i : Fin 128) :
    Layout.proposal b w ((proposalTape b w v i).window 0 (Layout.perturbWords b w)) =
      (Layout.sample b w (Layout.words (Layout.sampleWords b w) v)).1 i := by
  apply congrArg (Layout.proposal b w)
  funext j
  simp only [proposalTape,Compiled.Tape.window,Nat.zero_add]
  change _ = Layout.words (Layout.sampleWords b w) _
    (Fin.castAdd _ (finProdFinEquiv (i,j)))
  unfold inputWords Layout.words
  apply Fin.ext
  simp only [Fin.val_castAdd,finProdFinEquiv_apply_val]
  rw [Nat.add_comm j.val,Nat.mul_comm (Layout.perturbWords b w)]

/-- The white rows of a proposal window occupy its front. -/
theorem proposal_rows (b w : ℕ) (f : Compiled.Tape) :
    (Layout.proposal b w (f.window 0 (Layout.perturbWords b w))).1 =
      Layout.rows ((136+w)*8) (Layout.warp b)
        (f.window 0 (((136+w)*8)*Layout.warpWords b)) :=
  rfl

/-- The comparison words of a proposal window follow its white rows. -/
theorem proposal_words (b w : ℕ) (f : Compiled.Tape) :
    (Layout.proposal b w (f.window 0 (Layout.perturbWords b w))).2 =
      f.window (((136+w)*8)*Layout.warpWords b) 3 := by
  funext j
  change f (0 + (((136+w)*8)*Layout.warpWords b + j.val)) = f (_ + j.val)
  rw [Nat.zero_add]

/-- The first component is the tape that the white sampler reads. -/
theorem proposal_white (b w : ℕ) (f : Compiled.Tape) :
    (Layout.proposal b w (f.window 0 (Layout.perturbWords b w))).1 = White.tapes b w f :=
  proposal_rows b w f

/-- The second component is the three-word window after the white tape. -/
theorem proposal_decision {p : White.Entry.Params} (hb : 2 ≤ p.base) (f : Compiled.Tape) :
    (Layout.proposal p.base p.width (f.window 0 (Layout.perturbWords p.base p.width))).2 =
      f.window (White.Entry.tapeWords p) 3 := by
  rw [proposal_words,White.stride hb]
  rfl

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
