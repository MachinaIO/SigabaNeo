import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTieSites

/-!
# Offsets of the white sampler in the shared IR tape

A warp owns one row of the tape. It starts with 24 rounds of proposal
words, 32 per round for a candidate of one word and 64 for a candidate of
two, where the second word of a lane lies 32 places after the first. The
24 tie triples follow.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open Entry (Params Id Active)
set_option exponentiation.threshold 512

variable {b w : ℕ}

/-- Tape words of one candidate. -/
def depth (sh : ℕ) : ℕ := if sh = 0 then 1 else 2

theorem depth_cases (sh : ℕ) :
    (sh = 0 ∧ depth sh = 1 ∧ pace sh = 32 ∧ reserve sh = 768 ∧ row sh = 840) ∨
    (sh ≠ 0 ∧ depth sh = 2 ∧ pace sh = 64 ∧ reserve sh = 1536 ∧ row sh = 1608) := by
  rcases shape_cases sh with ⟨e,e₁,e₂,e₃,-⟩ | ⟨e,e₁,e₂,e₃,-⟩
  · exact .inl ⟨e,by rw [depth,ite_eq_left e],e₁,e₂,e₃⟩
  · exact .inr ⟨e,by rw [depth,ite_eq_right e],e₁,e₂,e₃⟩

/-- The shared reader takes one or two words by the same rule. -/
theorem size (hb : 2 ≤ b) : stepWords (whiteHalf b) = depth (Decision.shift b) := by
  rw [Candidate.half_eq hb,stepWords,depth]
  by_cases h : Decision.shift b = 0
  · rw [h,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  · rw [ite_eq_left (Nat.pow_lt_pow_right (by decide) (by omega)),ite_eq_right h]

theorem stride (hb : 2 ≤ b) : Layout.warpWords b = row (Decision.shift b) := by
  rw [Layout.warpWords,size hb]
  rcases depth_cases (Decision.shift b) with ⟨-,e,-,-,e₃⟩ | ⟨-,e,-,-,e₃⟩ <;> rw [e,e₃]

/-- The prefix and the optional suffix share one row. -/
def tapes (b w : ℕ) (f : Tape) : Run.White b w :=
  Layout.rows ((136+w)*8) (Layout.warp b)
    (f.window 0 (((136+w)*8) * Layout.warpWords b))

theorem tapes_bytes (b w : ℕ) (v : ByteArray) :
    tapes b w (inputWords v) = Layout.rows ((136+w)*8) (Layout.warp b)
      (Layout.words (((136+w)*8)*Layout.warpWords b) v) := by
  rw [tapes,inputWords_window]

/-- The words of candidate `i` of warp `k`, where `i/32` is the round and
`i%32` the lane. -/
def proposal (b : ℕ) (f : Tape) (k i : ℕ) : Words64 (stepWords (whiteHalf b)) :=
  fun j => f (k*row (Decision.shift b)+(i/32*pace (Decision.shift b)+j.val*32+i%32))

def suffix (sh : ℕ) (f : Tape) (k i : ℕ) : Words64 3 :=
  f.window (k*row sh+reserve sh+3*i) 3

theorem proposal_at (hb : 2 ≤ b) (f : Tape) (k : Fin ((136+w)*8)) (i : Fin 768) :
    (tapes b w f k).1 i = proposal b f k.val i.val := by
  funext j
  change f (0 + ((Layout.laneIndex _ (i,j)).val + Layout.warpWords b * k.val)) = _
  have lt : j.val < depth (Decision.shift b) := lt_of_lt_of_eq j.isLt (size hb)
  have wide : stepWords (whiteHalf b)*32 = pace (Decision.shift b) := by
    rw [size hb]
    rcases depth_cases (Decision.shift b) with ⟨-,e,e₁,-,-⟩ | ⟨-,e,e₁,-,-⟩ <;> rw [e,e₁]
  have key : (i.val/32*stepWords (whiteHalf b)+j.val)*32 =
      i.val/32*pace (Decision.shift b)+j.val*32 := by
    rw [Nat.add_mul,Nat.mul_assoc,wide]
  rw [Layout.laneIndex_val,stride hb,key]
  unfold proposal
  congr 1
  rw [Nat.mul_comm (row _) k.val]
  omega

theorem suffix_at (hb : 2 ≤ b) (f : Tape) (k : Fin ((136+w)*8)) (i : Fin 24) :
    (tapes b w f k).2 i = suffix (Decision.shift b) f k.val i.val := by
  funext j
  change f (0 + (24 * stepWords (whiteHalf b) * 32 + (j.val+3*i.val) +
    Layout.warpWords b*k.val)) =
      f (k.val*row (Decision.shift b)+reserve (Decision.shift b)+3*i.val+j.val)
  rw [stride hb,size hb,Nat.mul_comm (row _) k.val]
  congr 1
  rcases depth_cases (Decision.shift b) with ⟨-,e,-,e₂,-⟩ | ⟨-,e,-,e₂,-⟩ <;>
    rw [e,e₂] <;> omega

variable {p : Params} {t : Id p} {f : Tape} {R : Loc → Prop}

/-- The first word of a candidate is the word that its lane loads at the
head of the round. -/
theorem proposal_word (f : Tape) (t : Id p) (r : ℕ) :
    firstWord (proposal p.base f (Entry.warp t) (r*32+Entry.lane t)) = f (Entry.word t r) := by
  have hl := Entry.lane_lt t
  unfold firstWord proposal Entry.word Entry.Params.shift
  congr 1
  change _ + ((r*32+Entry.lane t)/32*pace (Decision.shift p.base) + 0*32 +
    (r*32+Entry.lane t)%32) = _
  rw [show (r*32+Entry.lane t)/32 = r by omega,show (r*32+Entry.lane t)%32 = Entry.lane t by omega]
  omega

/-- A two-word candidate takes its offset from the word that the lane
loads 256 bytes after the first. -/
theorem proposal_second (hb : 2 ≤ p.base) (two : p.shift ≠ 0) (f : Tape) (t : Id p) (r : ℕ) :
    extraWord (proposal p.base f (Entry.warp t) (r*32+Entry.lane t)) = f (Entry.second t r) := by
  have hl := Entry.lane_lt t
  have big : 2^21 < whiteHalf p.base := by
    rw [Candidate.half_eq hb]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero two))
  unfold extraWord
  rw [dite_eq_left big]
  unfold proposal Entry.second Entry.word Entry.Params.shift
  change f (_ + ((r*32+Entry.lane t)/32*pace (Decision.shift p.base) + 1*32 +
    (r*32+Entry.lane t)%32)) = _
  congr 1
  rw [show (r*32+Entry.lane t)/32 = r by omega,show (r*32+Entry.lane t)%32 = Entry.lane t by omega]
  omega

/-- A one-word candidate has no second word. -/
theorem proposal_single (hb : 2 ≤ p.base) (one : p.shift = 0) (f : Tape) (k i : ℕ) :
    extraWord (proposal p.base f k i) = 0 := by
  have small : ¬2^21 < whiteHalf p.base := by
    rw [Candidate.half_eq hb,show Decision.shift p.base = 0 from one]
    exact lt_irrefl _
  unfold extraWord
  rw [dite_eq_right small]

theorem tie_word (sh k i j : ℕ) :
    k*row sh+reserve sh+3*i+j = Lanes.tieWord (depth sh) k i j := by
  unfold Lanes.tieWord
  rcases depth_cases sh with ⟨-,e,-,e₂,e₃⟩ | ⟨-,e,-,e₂,e₃⟩ <;> rw [e,e₂,e₃]

theorem suffix_word (sh : ℕ) (f : Tape) (k i : ℕ) (j : Fin 3) :
    suffix sh f k i j = f (Lanes.tieWord (depth sh) k i j.val) := by
  rw [← tie_word]
  rfl

theorem suffix_load (h : Entry.Input p (fun i => (f i).val))
    (act : Active t) {i : ℕ} (hi : i < 24) (j : Fin 3)
    (hr : ∀ l, p.coins.field 8 (Lanes.tieWord (depth p.shift) (Entry.warp t) i j.val) l → R l) :
    Load ((Entry.machine p).env t) R (Entry.machine p).init (.sp .global) 8
      (p.coins.addr + 8*(Entry.warp t*row p.shift+reserve p.shift+3*i) + 8*j.val)
      (suffix p.shift f (Entry.warp t) i j).val := by
  have top := Entry.row_lt act
  have hj := j.isLt
  have lt : Lanes.tieWord (depth p.shift) (Entry.warp t) i j.val < Entry.tapeWords p := by
    rw [← tie_word]
    rcases depth_cases p.shift with ⟨-,-,-,e₂,e₃⟩ | ⟨-,-,-,e₂,e₃⟩ <;> rw [e₃] at top <;>
      rw [e₂,e₃] <;> omega
  have hv := h.words _ lt
  rw [suffix_word]
  have load := Buffer.load h.source h.admit rfl
    (.inr rfl) (by omega) t hr hv
  have lim := h.source.top h.admit
  rw [Native.add_val (by omega)] at load
  rw [show p.coins.addr + 8*(Entry.warp t*row p.shift+reserve p.shift+3*i) + 8*j.val =
      p.coins.addr + 8*Lanes.tieWord (depth p.shift) (Entry.warp t) i j.val by
        rw [← tie_word]
        ring]
  exact load

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
