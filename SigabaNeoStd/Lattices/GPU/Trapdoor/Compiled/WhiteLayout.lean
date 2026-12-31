import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTieSites

/-!
# Offsets of the white sampler in the shared IR tape
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open Entry (Params Id Active)
set_option exponentiation.threshold 512

private theorem size : stepWords (whiteHalf 2) = 1 := by
  rw [Candidate.white_half,stepWords,ite_eq_right (lt_irrefl _)]

theorem stride : Layout.warpWords 2 = 840 := by
  rw [Layout.warpWords,size]

/-- The prefix and the optional suffix share one 840-word row. -/
def tapes (f : Tape) : Run.White 2 31 :=
  Layout.rows ((136+31)*8) (Layout.warp 2)
    (f.window 0 (((136+31)*8) * Layout.warpWords 2))

theorem tapes_bytes (v : ByteArray) :
    tapes (inputWords v) = Layout.rows ((136+31)*8) (Layout.warp 2)
      (Layout.words (((136+31)*8)*Layout.warpWords 2) v) := by
  rw [tapes,inputWords_window]

def proposal (f : Tape) (k i : ℕ) : Words64 (stepWords (whiteHalf 2)) :=
  fun _ => f (k*840+i)

def suffix (f : Tape) (k i : ℕ) : Words64 3 :=
  f.window (k*840+768+3*i) 3

theorem proposal_at (f : Tape) (k : Fin ((136+31)*8)) (i : Fin 768) :
    (tapes f k).1 i = proposal f k.val i.val := by
  funext j
  change f (0 + ((Layout.laneIndex _ (i,j)).val + Layout.warpWords 2 * k.val)) = _
  have j0 : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (j.isLt.trans_le size.le))
  rw [Layout.laneIndex_val,j0,size,stride]
  unfold proposal
  congr 1
  omega

theorem suffix_at (f : Tape) (k : Fin ((136+31)*8)) (i : Fin 24) :
    (tapes f k).2 i = suffix f k.val i.val := by
  funext j
  change f (0 + (24 * stepWords (whiteHalf 2) * 32 + (j.val+3*i.val) +
    Layout.warpWords 2*k.val)) = f (k.val*840+768+3*i.val+j.val)
  rw [stride,size]
  congr 1
  omega

variable {p : Params} {t : Id p} {f : Tape} {R : Loc → Prop}

theorem proposal_word (f : Tape) (t : Id p) (r : ℕ) :
    firstWord (proposal f (Entry.warp t) (r*32+Entry.lane t)) = f (Entry.word t r) := by
  unfold firstWord proposal Entry.word
  rw [Nat.add_assoc]

theorem suffix_word (f : Tape) (k i : ℕ) (j : Fin 3) :
    suffix f k i j = f (Lanes.tieWord 1 k i j.val) := by
  rfl

theorem suffix_load (h : Entry.Input p (fun i => (f i).val))
    (act : Active t) {i : ℕ} (hi : i < 24) (j : Fin 3)
    (hr : ∀ l, p.coins.field 8 (Lanes.tieWord 1 (Entry.warp t) i j.val) l → R l) :
    Load ((Entry.machine p).env t) R (Entry.machine p).init (.sp .global) 8
      (p.coins.addr + 8*(Entry.warp t*840+768+3*i) + 8*j.val)
      (suffix f (Entry.warp t) i j).val := by
  have lt : Lanes.tieWord 1 (Entry.warp t) i j.val < Entry.tapeWords := by
    unfold Active at act
    unfold Lanes.tieWord Entry.tapeWords
    omega
  have hv := h.words _ lt
  rw [suffix_word]
  have load := Buffer.load h.source h.admit rfl
    (.inr rfl) (by unfold Entry.tapeWords at *; omega) t hr hv
  have lim := h.source.top h.admit
  rw [Native.add_val (by unfold Entry.tapeWords at *; omega)] at load
  rw [show p.coins.addr + 8*(Entry.warp t*840+768+3*i) + 8*j.val =
      p.coins.addr + 8*Lanes.tieWord 1 (Entry.warp t) i j.val by unfold Lanes.tieWord; ring]
  exact load

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
