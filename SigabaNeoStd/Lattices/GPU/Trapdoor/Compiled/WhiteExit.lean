import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOverflowSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBallotSites
import SigabaNeoStd.GPU.PTX.Block.LaneSet

/-!
# The exits of a white warp

A warp of white leaves its last round in one of two ways. A warp with fewer than 128 samples
runs instructions 2239 to 2256: its 32 lanes together clear every unused word of the output row
exactly once and lane zero raises the status word to at least one. A warp with a full row, and
a warp beyond the tape, enters at the `exit` of instruction 2256 and writes nothing.

Both exits are complete runs of the warp against the status word. The lanes never meet again,
so the runs of the single lanes compose in parallel and hold at the rank of a warp.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Exit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open Overflow (Ready status cell cleared arrived fills slot)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {p : Params} {R : Loc → Prop} {N : Mem} {x : State (Id p)} {result : Id p → ℕ}
  {k n l cap : ℕ} {W : WriteSet} {loc : Loc}

/-- The unused words of the output row of warp `k` when it holds `n` samples. -/
def tail (p : Params) (k n : ℕ) (l : Loc) : Prop :=
  ∃ i, n ≤ i ∧ i < 128 ∧ p.draw.field 8 (k*128+i) l

/-- Every lane of a warp below the end of the grid exists. -/
theorem lane_exists (hk : k < 2*p.blocks) (hl : l < 32) :
    ∃ t : Id p, Entry.warp t = k ∧ lane t = l := by
  have hb : k/2 < p.blocks*1*1 := by omega
  have ht : k%2*32+l < 64*1*1 := by omega
  refine ⟨((⟨k/2,hb⟩,⟨k%2*32+l,ht⟩) : Id p),?_,?_⟩
  · change (k/2*64+(k%2*32+l))/32 = k
    omega
  · change (k/2*64+(k%2*32+l))%32 = l
    omega

theorem slot_eq (f i : ℕ) : slot (f*128) n l i = f*128+(n+l+32*i) := by
  unfold slot
  omega

/-- A word that a lane clears is an unused word of the row of its warp. -/
theorem cleared_tail {t : Id p} (hw : Entry.warp t = k) (h : cleared t n loc) : tail p k n loc := by
  obtain ⟨i,hi,hc⟩ := h
  have lt := Overflow.slot_lt hi
  refine ⟨n+lane t+32*i,by omega,lt,?_⟩
  rw [← hw,← slot_eq]
  exact hc

/-- The lanes of a warp clear exactly the unused words of its row. -/
theorem tail_iff (hk : k < 2*p.blocks) :
    tail p k n loc ↔ ∃ t : Id p, Entry.warp t = k ∧ cleared t n loc := by
  constructor
  · rintro ⟨i,lo,hi,hf⟩
    obtain ⟨l,hl,j,hj,e⟩ := Overflow.slot_cover (f := k*128) lo hi
    obtain ⟨t,hw,rfl⟩ := lane_exists (p := p) hk hl
    refine ⟨t,hw,j,hj,?_⟩
    change p.draw.field 8 (slot (Entry.warp t*128) n (lane t) j) loc
    rw [hw,e]
    exact hf
  · rintro ⟨t,hw,h⟩
    exact cleared_tail hw h

theorem owners (hk : k < 2*p.blocks) :
    Owners (Ballot.warpOf (p := p) k) (tail p k n) (fun t => cleared t n) := by
  refine ⟨fun _ => tail_iff hk,?_⟩
  rintro t u ht hu _ ⟨_,_,a⟩ ⟨_,_,b⟩
  exact (Overflow.cell_unique (Eq.trans ht (Eq.symm hu)) a b).1

/-- The unused words of an active warp lie in front of the status word. -/
theorem tail_apart (hk : k < p.warps) (h : tail p k n loc) : ¬(status p).owns loc := by
  obtain ⟨i,_,hi,a,ha,rfl⟩ := h
  have rows := Overflow.rows_le p
  intro own
  obtain ⟨b,hb,e⟩ := (Buffer.maximum_owns _).mp own
  have := (Loc.heap.inj e).2
  omega

/-- The overflow exit of an active warp with `n < 128` samples. The warp clears the unused
words of its row, lane zero contributes one to the status word and every lane exits. -/
theorem overflow (h : Ready p) (hk : k < p.warps) (hb : k < 2*p.blocks) (hn : n < 128)
    (pre : LaneSet (machine p) (Ballot.warpOf k) R W x N
      (fun t s => Abs s 2239 (arrived t n)))
    (zero : ∀ i, n ≤ i → i < 128 → p.draw.initialized N 8 (k*128+i) 0)
    (apart : ∀ l, (status p).owns l → ¬R l)
    (different : ∀ l, W l → ¬tail p k n l)
    (free : ∀ l, W l ∨ tail p k n l → ¬R l)
    (sep : ∀ l, W l → ¬(status p).owns l)
    (res : ∀ t : Id p, Entry.warp t = k → result t = if lane t = 0 then 1 else 0) :
    Maximum.Run (machine p) (Ballot.warpOf k) 1 (status p) 1 result R
      (fun l => W l ∨ tail p k n l) x N := by
  refine pre.finish (owners hb) different free
    (fun l a => a.elim (sep l) (tail_apart hk)) apart ?_ ?_
  · intro t ht
    rw [res _ ht]
    split <;> omega
  · intro t z ht hz
    have hw : Entry.warp t = k := ht
    have act : Active t := by
      unfold Active
      rw [hw]
      exact hk
    rw [res _ ht]
    refine Overflow.white_run h act hn hz ?_ (fun l c => free l (.inr (cleared_tail hw c)))
    intro i hi
    have lt := Overflow.slot_lt hi
    rw [hw,slot_eq]
    exact zero _ (by omega) lt

/-- The final instruction contributes zero whether or not another warp failed. -/
theorem normal (plain : p.shift ≠ 11)
    (pre : LaneSet (machine p) (Ballot.warpOf k) R W x N
      (fun _ z => z.fault = false ∧ z.pc = 2256))
    (apart : ∀ l, (status p).owns l → ¬R l)
    (free : ∀ l, W l → ¬R l) (sep : ∀ l, W l → ¬(status p).owns l)
    (res : ∀ t : Id p, Entry.warp t = k → result t = 0) :
    Maximum.Run (machine p) (Ballot.warpOf k) 1 (status p) cap result R W x N := by
  have done : Maximum.Run (machine p) (Ballot.warpOf k) 1 (status p) cap result R
      (fun l => W l ∨ blank l) x N := by
    refine pre.finish (Owners.none _) (fun _ _ b => b)
      (fun l a => free l (a.elim id False.elim)) (fun l a => sep l (a.elim id False.elim))
      apart ?_ ?_
    · intro t ht
      rw [res _ ht]
      exact Nat.zero_le _
    · intro t z ht hz
      rw [res _ ht]
      exact Overflow.white_direct (ρ := []) plain ⟨hz.1,hz.2,fun _ _ a => by cases a⟩
  simpa only [blank,or_false] using done

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Exit
