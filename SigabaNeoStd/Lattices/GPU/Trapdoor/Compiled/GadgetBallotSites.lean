import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBroadcastGroup

/-!
# One ballot for all draws of the eight lanes of a coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (machine Id)
open Broadcast (group)

def site : Site := ⟨505,437,132,438⟩

theorem site_code (base w : ℕ) : site.Code (kernel base w).body := rfl

variable {p : Entry.Params} {k l c : ℕ} {f : ℕ → Bool} {s : Thread} {v : Site}
  {x : State (Id p)} {R W : Loc → Prop} {M N : Mem} {H : Id p → Thread → Prop}
  {ρ : SymRegs} {b a : UInt64}

/-- The octet of the group of coefficient `k` inside its physical warp. -/
def octet (k : ℕ) : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩

/-- The position of the group of coefficient `k` inside its physical warp. -/
def position (k : ℕ) : ℕ := (octet k).val*8

theorem position_eq (k : ℕ) : position k = k%4*8 := rfl

theorem position_le (k : ℕ) : position k+8 ≤ 32 := by
  have := (octet k).isLt
  unfold position
  omega

/-- A thread of the group sits at lane `Entry.lane t` of the octet. -/
theorem lane_val {t : Id p} (ht : group k t) :
    ((machine p).env t).lane.val = (octet k).val*8+Entry.lane t := by
  have hc : Entry.coeff t = k := ht
  rw [Broadcast.lane_val,hc]
  rfl

/-! ## Any ballot of the kernel -/

/-- The exchange of one lane, from its raw registers. -/
theorem lane (code : v.Code (kernel p.base p.width).body) {t : Id p} (ht : group k t)
    (h : v.Ready f (octet k) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers (octet k) v.pc f) (v.cast f (octet k) s) :=
  h.exchange code (Entry.lane_lt t) (lane_val ht)

/-- All lanes of a group take the ballot in one step. Lane `t` votes
`f (Entry.lane t)` and every lane receives the word `word f (position k)`. -/
theorem octets (code : v.Code (kernel p.base p.width).body) (hk : k < 8*p.blocks)
    (ready : ∀ t : Id p, group k t → v.Ready f (octet k) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after v f (octet k) x) :=
  spec (Broadcast.cover hk) (fun _ _ => code) (fun t _ => Entry.lane_lt t)
    (fun _ ht => lane_val ht) ready

/-- Join the divergent paths of the eight lanes of coefficient `k` and issue
their common ballot. Retain a finite set of local states for the
continuation. -/
theorem gather (code : v.Code (kernel p.base p.width).body) (hk : k < 8*p.blocks)
    (rd wr : Id p → Loc → Prop)
    (inputs : ∀ t, Entry.coeff t = k → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, Entry.coeff t = k ∧ wr t l)
    (free : ∀ t u, Entry.coeff t = k → Entry.coeff u = k →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, Entry.coeff t = k →
      Choice.FiniteLane (machine p) t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, Entry.coeff t = k → H t s → v.Ready f (octet k) (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : Id p → Thread → Prop, (∀ t, Entry.coeff t = k → Set.Finite {s | F t s}) ∧
      (∀ t s, Entry.coeff t = k → F t s → Voted v f (octet k) H t s) ∧
      Choice.Run (machine p) (fun t => Entry.coeff t = k) 1 R W x N F :=
  collect (grp := fun t : Id p => Entry.coeff t = k) (Broadcast.cover hk) (fun _ _ => code)
    (fun t _ => Entry.lane_lt t) (fun _ ht => lane_val ht) rd wr inputs outputs free go
    ready start

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
