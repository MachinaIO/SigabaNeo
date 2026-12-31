import SigabaNeoStd.GPU.PTX.Block.Exchange
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryLayout

/-!
# Eight-lane groups of `gadget_kernel`

A block of the launch has 64 threads, so it holds two physical warps of four
octets each. The eight threads that serve coefficient `k` are exactly one
octet: thread `g` has coefficient `g/8`, and 64 is a multiple of 8, so the
groups are aligned with the octets of the physical warps. Lane `Entry.lane t`
of the group sits at the physical lane `Entry.coeff t%4*8+Entry.lane t`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Broadcast
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (machine Id)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {p : Entry.Params} {k i : ℕ}

/-- The eight threads that serve coefficient `k`. -/
def group (k : ℕ) (t : Id p) : Prop := Entry.coeff t = k

instance (t : Id p) : Decidable (group k t) := inferInstanceAs (Decidable (_ = _))

private theorem tid_lt (t : Id p) : t.2.val < 64 := t.2.isLt

/-- The thread of lane `i` in the group of coefficient `k`. -/
def member (hk : k < 8*p.blocks) (hi : i < 8) : Id p :=
  (⟨k/8,by omega⟩,⟨k%8*8+i,by omega⟩)

theorem member_coeff (hk : k < 8*p.blocks) (hi : i < 8) :
    Entry.coeff (member (p := p) hk hi) = k := by
  change (k/8*64+(k%8*8+i))/8 = k
  omega

theorem member_lane (hk : k < 8*p.blocks) (hi : i < 8) :
    Entry.lane (member (p := p) hk hi) = i := by
  change (k/8*64+(k%8*8+i))%8 = i
  omega

theorem member_group (hk : k < 8*p.blocks) (hi : i < 8) : group k (member (p := p) hk hi) :=
  member_coeff hk hi

/-- A group exists only below the end of the grid. -/
theorem group_lt {t : Id p} (h : group k t) : k < 8*p.blocks := by
  have hb := Entry.thread_lt t
  have hc : Entry.thread t/8 = k := h
  omega

/-- Every lane index below 8 occurs in the group. -/
theorem exists_lane (hk : k < 8*p.blocks) (hi : i < 8) :
    ∃ t : Id p, group k t ∧ Entry.lane t = i :=
  ⟨member hk hi,member_group hk hi,member_lane hk hi⟩

/-- A group holds at most one thread at each lane index. -/
theorem lane_unique {s t : Id p} (hs : group k s) (ht : group k t)
    (hl : Entry.lane s = Entry.lane t) : s = t :=
  Entry.coeff_unique (hs.trans ht.symm) hl

theorem eq_member (hk : k < 8*p.blocks) (hi : i < 8) {t : Id p} (ht : group k t)
    (hl : Entry.lane t = i) : t = member hk hi :=
  lane_unique ht (member_group hk hi) (hl.trans (member_lane hk hi).symm)

theorem existsUnique_lane (hk : k < 8*p.blocks) (hi : i < 8) :
    ∃! t : Id p, group k t ∧ Entry.lane t = i :=
  ⟨member hk hi,⟨member_group hk hi,member_lane hk hi⟩,fun _ h => eq_member hk hi h.1 h.2⟩

/-- The lane of a thread in its physical warp. -/
theorem lane_val (t : Id p) :
    ((machine p).env t).lane.val = Entry.coeff t%4*8+Entry.lane t := by
  have ht := tid_lt t
  change t.2.val%32 = (t.1.val*64+t.2.val)/8%4*8+(t.1.val*64+t.2.val)%8
  omega

/-- The octet of a thread in its physical warp. -/
theorem octet_val (t : Id p) : ((machine p).env t).lane.val/8 = Entry.coeff t%4 := by
  have hl := Entry.lane_lt t
  rw [lane_val]
  omega

theorem member_lane_val (hk : k < 8*p.blocks) (hi : i < 8) :
    ((machine p).env (member (p := p) hk hi)).lane.val = k%4*8+i := by
  rw [lane_val,member_coeff,member_lane]

/-- Two threads meet at an octet rendezvous exactly when they serve the same
coefficient. -/
theorem exchange_iff (t u : Id p) :
    part (machine p) (.exchange .octet) t u ↔ Entry.coeff u = Entry.coeff t := by
  have ht := tid_lt t
  have hu := tid_lt u
  change (u.1.val = t.1.val ∧
      (Block.Scope.exchange .octet = Block.Scope.cta ∨ u.2.val/8 = t.2.val/8)) ↔
    (u.1.val*64+u.2.val)/8 = (t.1.val*64+t.2.val)/8
  simp only [reduceCtorEq,false_or]
  omega

/-- The lanes of the octet of a thread are the lanes of its group. -/
theorem includes_iff (t : Id p) (j : Fin 32) :
    Span.octet.includes ((machine p).env t).lane j ↔ j.val/8 = Entry.coeff t%4 := by
  rw [← octet_val]
  rfl

/-- A group below the end of the grid is a complete octet exchange group. -/
theorem cover (hk : k < 8*p.blocks) : Cover (machine p) (group (p := p) k) .octet := by
  refine ⟨?_,?_,?_⟩
  · exact ⟨member hk (by decide : 0 < 8),member_group hk _⟩
  · intro t ht u
    have hc : Entry.coeff (p := p) t = k := ht
    exact (exchange_iff (p := p) t u).trans (by rw [hc]; rfl)
  · intro t ht j hj
    have hc : Entry.coeff (p := p) t = k := ht
    have hq : j.val/8 = k%4 := hc ▸ (includes_iff t j).mp hj
    have hi : j.val%8 < 8 := Nat.mod_lt _ (by decide)
    refine ⟨member hk hi,member_group hk hi,Fin.ext ?_⟩
    rw [member_lane_val]
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Broadcast
