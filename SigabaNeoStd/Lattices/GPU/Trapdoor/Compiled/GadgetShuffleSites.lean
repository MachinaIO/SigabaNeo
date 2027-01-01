import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBroadcastGroup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetShuffle

/-!
# Shuffling the decision for an eight-lane coefficient
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (machine Id)
open Broadcast (group)

def accept : Site := ⟨2606,2341,443,448,132,2342,2343⟩

theorem accept_code (base w : ℕ) : accept.Code (kernel base w).body := rfl

variable {p : Entry.Params} {k w l : ℕ} {f : ℕ → ℕ} {s : Thread} {v : Site}
  {x : State (Id p)} {R W : Loc → Prop} {M N : Mem} {H : Id p → Thread → Prop}

/-- Thread `t` of coefficient `k` is slot `Entry.lane t` of octet `k%4`. -/
theorem placed (k : ℕ) : Placed (machine p) (group (p := p) k) (k%4) Entry.lane := by
  intro t ht
  have hc : Entry.coeff t = k := ht
  exact ⟨Entry.lane_lt t,hc ▸ Broadcast.lane_val t⟩

/-- The mask of the group at position `g = k%4*8`, as register 132 holds it. -/
theorem member_group (k : ℕ) : member (k%4) = 255*2^(k%4*8) := by
  rw [member,Nat.mul_comm (k%4) 8]

private theorem octet_lt (k : ℕ) : k%4 < 4 := Nat.mod_lt _ (by decide)

/-! ## Any shuffle of the kernel -/

/-- The exchange of one lane, from its raw registers. -/
theorem lane (code : v.Code (kernel p.base p.width).body) (hw : w < 8) (t : Id p)
    (h : v.Ready f w (Entry.coeff t%4) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers v.pc (Entry.coeff t%4) f) (v.cast f w s) :=
  h.exchange code (octet_lt _) (Entry.lane_lt t) hw (Broadcast.lane_val t)

/-- The eight lanes of a coefficient take the shuffle in one step. Slot `l`
sends `f l` and every lane receives the word of slot `w`. -/
theorem octet (code : v.Code (kernel p.base p.width).body) (hk : k < 8*p.blocks) (hw : w < 8)
    (ready : ∀ t, Entry.coeff t = k → v.Ready f w (k%4) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after v f w x) :=
  spec (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) ready

/-- Continue the lanes of a coefficient that stop at the shuffle in finitely
many local states. -/
theorem follow (code : v.Code (kernel p.base p.width).body) (hk : k < 8*p.blocks) (hw : w < 8)
    (pre : Choice.Run (machine p) (group k) 1 R W x M H)
    (finite : ∀ t, Entry.coeff t = k → Set.Finite {s | H t s})
    (ready : ∀ t s, Entry.coeff t = k → H t s → v.Ready f w (k%4) (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = M l) :
    Choice.Run (machine p) (group k) 1 R W x M (Moved v f w H) :=
  moved pre finite (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) ready start

/-- Join the divergent paths of the eight lanes of a coefficient and issue
their common shuffle. Retain a finite set of local states for the
continuation. -/
theorem gather (code : v.Code (kernel p.base p.width).body) (hk : k < 8*p.blocks) (hw : w < 8)
    (rd wr : Id p → Loc → Prop)
    (inputs : ∀ t, Entry.coeff t = k → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, Entry.coeff t = k ∧ wr t l)
    (free : ∀ t u, Entry.coeff t = k → Entry.coeff u = k →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, Entry.coeff t = k →
      Choice.FiniteLane (machine p) t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, Entry.coeff t = k → H t s → v.Ready f w (k%4) (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : Id p → Thread → Prop, (∀ t, Entry.coeff t = k → Set.Finite {s | F t s}) ∧
      (∀ t s, Entry.coeff t = k → F t s → Moved v f w H t s) ∧
      Choice.Run (machine p) (group k) 1 R W x N F :=
  collect (Broadcast.cover hk) (fun _ _ => code) (octet_lt k) hw (placed k) rd wr
    inputs outputs free go ready start

/-- A lane of coefficient `k` is ready once its bank holds the operands with
the mask `255 << k%4*8`. -/
theorem ready_abs {ρ : SymRegs} {a : UInt64} (hw : w < 8) (h : Abs s v.pc ρ)
    (src : look ρ v.src = some a) (idx : look ρ v.idx = some (UInt64.ofNat w))
    (ctl : look ρ v.ctl = some 6175)
    (mask : look ρ v.mask = some (UInt64.ofNat (255*2^(k%4*8)))) (ha : a.toNat = f l) :
    v.Ready f w (k%4) l s :=
  Site.Ready.ofAbs h ⟨src,idx,ctl,member_group k ▸ mask,trivial⟩ ha hw (octet_lt k)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
