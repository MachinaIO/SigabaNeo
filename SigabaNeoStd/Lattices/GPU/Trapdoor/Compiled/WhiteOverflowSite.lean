import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOverflow
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryBoot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord

/-!
# The overflow suffix in white

White runs instructions 2239 to 2256 after its last round. The number of samples of the warp
is in register 26, the lane in 8, the first word of the output row in 13 and the output
pointer in 5. Registers 2034 to 2044 are scratch. The status word is the 32-bit word
`drawStatus w` of the output, behind the rows and the cached image.
A warp with a full row enters at the `exit` of instruction 2256.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Overflow
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

open WorkLayout (drawStatus imageIndex)

def white (w : ℕ) : Site := ⟨2239,26,8,13,5,2034,4*drawStatus w⟩

theorem white_code (sh w : ℕ) : Code (white w) (listing sh w) :=
  ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A launch whose output holds the rows and the status word. -/
structure Ready (p : Params) : Prop where
  bounded : Bounded p
  target : p.draw.Fits p.heap (4*drawStatus p.width+4)
  admit : (launch p).Admits (kernel p.base p.width)

variable {p : Params} {R : WriteSet} {M N : Mem} {t : Id p} {s : Thread} {k i : ℕ}
  {loc : Loc}

/-- The 32-bit status word behind the rows. -/
def status (p : Params) : Maximum.Word := p.draw.maximum 4 (drawStatus p.width) (.inl rfl)

/-- The `i`-th output word that a lane clears when its warp holds `k` samples. -/
def cell (t : Id p) (k i : ℕ) : Loc → Prop :=
  p.draw.field 8 (slot (Entry.warp t*128) k (lane t) i)

/-- All bytes that a lane clears. -/
def cleared (t : Id p) (k : ℕ) (loc : Loc) : Prop := ∃ i < fills k (lane t), cell t k i loc

/-- Registers of a lane that leaves its last round with `k` samples. -/
def arrived (t : Id p) (k : ℕ) : SymRegs := (26,u k)::frame t

theorem top (h : Ready p) : p.draw.addr + (4*drawStatus p.width+4) ≤ 2^64 :=
  h.target.top h.admit

/-- The rows end in front of the status word. -/
theorem rows_le (p : Params) : 8*(p.warps*128) ≤ 4*drawStatus p.width := by
  unfold Params.warps drawStatus imageIndex
  omega

theorem status_lt (h : Ready p) : 4*drawStatus p.width < 2^32 := by
  have := h.bounded.width
  unfold drawStatus imageIndex
  omega

theorem cell_lt (act : Active t) (hi : i < fills k (lane t)) :
    slot (Entry.warp t*128) k (lane t) i < p.warps*128 := by
  have := slot_lt hi
  unfold Active at act
  unfold slot
  omega

/-- The cleared words lie in front of the status word. -/
theorem cell_apart (act : Active t) (hi : i < fills k (lane t)) (hc : cell t k i loc) :
    ¬(status p).owns loc := by
  have lt := cell_lt act hi
  have rows := rows_le p
  intro own
  obtain ⟨a,ha,rfl⟩ := hc
  obtain ⟨b,hb,e⟩ := (Buffer.maximum_owns _).mp own
  have := (Loc.heap.inj e).2
  omega

/-- Different lanes clear different words. -/
theorem cell_unique {t' : Id p} {i' : ℕ} (hw : Entry.warp t = Entry.warp t') (hc : cell t k i loc)
    (hc' : cell t' k i' loc) : t = t' ∧ i = i' := by
  have e := Buffer.unique hc hc'
  rw [hw] at e
  obtain ⟨hl,hi⟩ := slot_unique (lane_lt t) (lane_lt t') e
  exact ⟨thread_unique (by rw [thread_eq,thread_eq,hw,hl]),hi⟩

theorem start (h : Ready p) (act : Active t) (hk : k < 128) (hs : Abs s 2239 (arrived t k)) :
    Start (white p.width) s k (lane t) (Entry.warp t*128) p.draw.addr := by
  have hl := lane_lt t
  have hw := warp_small h.bounded t
  have top := top h
  have rows := rows_le p
  have wide := h.bounded.width
  unfold Active at act
  unfold Params.warps at act rows
  refine ⟨hs.1,hs.2.1,?_,?_,?_,?_,hk,hl,by omega,by omega⟩
  · have e := hs.2.2 26 (u k) rfl
    rwa [toNat_ofNat_lt (by omega)] at e
  · have e := hs.2.2 8 (u (lane t)) rfl
    rwa [toNat_ofNat_lt (by omega)] at e
  · have e := hs.2.2 13 (u (Entry.warp t*128)) rfl
    rwa [toNat_ofNat_lt (by omega)] at e
  · have e := hs.2.2 5 (u p.draw.addr) rfl
    rwa [toNat_ofNat_lt (by omega)] at e

/-- A store into a white row, for either an accepted value or a zero fill. -/
theorem Ready.store (h : Ready p) {j v : ℕ} (lt : j < p.warps*128)
    (data : p.draw.initialized N 8 j v) (t : Id p) :
    Store ((machine p).env t) N (.sp .global) 8 (p.draw.addr + 8*j) v (p.draw.field 8 j) := by
  have le := top h
  have rows := rows_le p
  have e := Buffer.address (i := j) (w := 8) h.target h.admit rfl (.inr rfl) (by omega) t
  rw [Native.add_val (by omega)] at e
  refine Store.of_map e ?_ (fun _ => Iff.rfl) ?_
  · intro a b same
    exact Nat.add_left_cancel (Loc.heap.inj same).2
  · rw [Nat.mod_eq_of_lt data.1]
    exact data.2

/-- The zero store of a lane into one of its words, for any final memory that holds zero
there. -/
theorem put (h : Ready p) (act : Active t) (hi : i < fills k (lane t))
    (zero : p.draw.initialized N 8 (slot (Entry.warp t*128) k (lane t) i) 0) :
    Store ((machine p).env t) N (.sp .global) 8
      (p.draw.addr + 8*slot (Entry.warp t*128) k (lane t) i) 0 (cell t k i) :=
  h.store (cell_lt act hi) zero t

theorem word (h : Ready p) (t : Id p) :
    ((machine p).env t).bytes (.sp .global) (status p).n (status p).n
      (p.draw.addr + (white p.width).status) = some (status p).locs := by
  have top := top h
  have e := Buffer.atomicAddress (Buffer.address (i := drawStatus p.width) (w := 4) h.target
    h.admit rfl (.inl rfl) le_rfl t)
  rw [Native.add_val (by omega)] at e
  exact e

/-- Instructions 2239 to 2256 of white. The lane clears exactly its unused words, lane zero
raises the status word to at least one, and every lane exits. -/
theorem white_run (h : Ready p) (act : Active t) (hk : k < 128)
    (hs : Abs s 2239 (arrived t k))
    (zero : ∀ i < fills k (lane t), p.draw.initialized N 8 (slot (Entry.warp t*128) k (lane t) i) 0)
    (free : ∀ loc, cleared t k loc → ¬R loc) :
    Maximum.Path (machine p) t (status p) R M N (Maximum.halt (machine p) t) s (cleared t k)
      (if lane t = 0 then 1 else 0) := by
  have top := top h
  have small := status_lt h
  exact run (W := cell t k) (white_code p.shift p.width) (listed h.bounded.plain t)
    (start h act hk hs)
    (fun i hi => put h act hi (zero i hi)) (fun i hi loc hc => free loc ⟨i,hi,hc⟩) rfl
    (by change p.draw.addr + 4*drawStatus p.width < 2^64; omega)
    (by change 4*drawStatus p.width < 2^64; omega) (fun _ => word h t)

/-- Instructions 2239 to 2256 on a lane other than lane zero: an ordinary lane segment, which
issues no atomic. -/
theorem white_quiet (h : Ready p) (act : Active t) (hk : k < 128)
    (hs : Abs s 2239 (arrived t k))
    (zero : ∀ i < fills k (lane t), p.draw.initialized N 8 (slot (Entry.warp t*128) k (lane t) i) 0)
    (free : ∀ loc, cleared t k loc → ¬R loc) (ne : lane t ≠ 0) :
    ∃ z, Lane (machine p) t R M N s z (cleared t k) ∧ Maximum.halt (machine p) t z :=
  quiet (W := cell t k) (white_code p.shift p.width) (listed h.bounded.plain t)
    (start h act hk hs)
    (fun i hi => put h act hi (zero i hi)) (fun i hi loc hc => free loc ⟨i,hi,hc⟩) ne

/-- Instruction 2256 of white, entered directly by a warp with a full row and by a warp
beyond the tape. The lane writes nothing and issues no atomic. -/
theorem white_leave {ρ : SymRegs} (plain : p.shift ≠ 11) (hs : Abs s 2256 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Maximum.halt (machine p) t z :=
  leave (white_code p.shift p.width) (listed plain t) hs.1 hs.2.1

theorem white_direct {ρ : SymRegs} (plain : p.shift ≠ 11) (hs : Abs s 2256 ρ) :
    Maximum.Path (machine p) t (status p) R M N (Maximum.halt (machine p) t) s blank 0 :=
  direct (white_code p.shift p.width) (listed plain t) hs.1 hs.2.1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Overflow
