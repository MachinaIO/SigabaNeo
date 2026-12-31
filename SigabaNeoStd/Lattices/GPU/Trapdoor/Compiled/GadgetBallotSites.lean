import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBroadcastGroup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerSites

/-!
# The two ballots of gadget_kernel

Instruction 396 collects the acceptance predicate of register 344 under the
member mask of register 190 into register 345. Instruction 2854 collects the
predicate of register 2552 under the same mask into register 2553.

Register 190 holds `255 << g`, where `g = 8*(k%4)` is the position of the
group of coefficient `k` inside its physical warp. The eight threads of the
coefficient meet alone. Thread `t` contributes bit `g+Entry.lane t`, and all
eight receive `word f g`. The winner selection of `GadgetWinnerSites` starts
from the state that the ballot leaves.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (machine Id)
open Broadcast (group)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The instructions -/

/-- The ballot of the first copy of a round. -/
def first : Site := ⟨396,344,190,345⟩

/-- The ballot of the second copy of a round. -/
def second : Site := ⟨2854,2552,190,2553⟩

theorem first_code : first.Code gadget_kernel.body := rfl

theorem second_code : second.Code gadget_kernel.body := rfl

/-! ## Groups of a block of 64 threads -/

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
theorem lane (code : v.Code gadget_kernel.body) {t : Id p} (ht : group k t)
    (h : v.Ready f (octet k) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers (octet k) v.pc f) (v.cast f (octet k) s) :=
  h.exchange code (Entry.lane_lt t) (lane_val ht)

/-- All lanes of a group take the ballot in one step. Lane `t` votes
`f (Entry.lane t)` and every lane receives the word `word f (position k)`. -/
theorem octets (code : v.Code gadget_kernel.body) (hk : k < 8*p.blocks)
    (ready : ∀ t : Id p, group k t → v.Ready f (octet k) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after v f (octet k) x) :=
  spec (Broadcast.cover hk) (fun _ _ => code) (fun t _ => Entry.lane_lt t)
    (fun _ ht => lane_val ht) ready

/-- Join the divergent paths of the eight lanes of coefficient `k` and issue
their common ballot. Retain a finite set of local states for the
continuation. -/
theorem gather (code : v.Code gadget_kernel.body) (hk : k < 8*p.blocks)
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

/-! ## The ballot at instruction 396 -/

theorem first_ready (safe : s.fault = false) (line : s.pc = 396)
    (flag : s.regs 344 = some (f l).toNat) (full : s.regs 190 = some (255*2^position k)) :
    first.Ready f (octet k) l s :=
  ⟨safe,line,flag,full⟩

/-- The raw facts of the first ballot from a symbolic state. -/
theorem first_ready_abs (h : Abs s 396 ρ) (flag : look ρ 344 = some b)
    (vote : b.toNat = (f l).toNat) (full : look ρ 190 = some (u (255*2^position k))) :
    first.Ready f (octet k) l s :=
  Site.Ready.ofAbs (v := first) h flag vote full

/-- The lane after the first ballot. Register 345 holds the word of the group. -/
theorem first_cast (h : first.Ready f (octet k) l s) :
    (first.cast f (octet k) s).fault = false ∧ (first.cast f (octet k) s).pc = 397 ∧
      (first.cast f (octet k) s).regs 345 = some (word f (position k)) ∧
      ∀ r, r ≠ 345 → (first.cast f (octet k) s).regs r = s.regs r :=
  h.cast

/-- The symbolic state after the first ballot keeps every listed register. -/
theorem first_abs (h : Abs s 396 ρ) (f : ℕ → Bool) (k : ℕ) :
    Abs (first.cast f (octet k) s) 397 ((345,u (word f (position k)))::ρ) :=
  Site.cast_abs (v := first) h f (octet k)

theorem first_lane {t : Id p} (ht : group k t)
    (h : first.Ready f (octet k) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers (octet k) 396 f)
      (first.cast f (octet k) s) :=
  lane first_code ht h

theorem first_octets (hk : k < 8*p.blocks)
    (ready : ∀ t : Id p, group k t → first.Ready f (octet k) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after first f (octet k) x) :=
  octets first_code hk ready

/-- The operands of the first winner selection after the first ballot. -/
theorem first_operands (mask : look ρ 190 = some (u (255*2^position k)))
    (place : look ρ 188 = some (u (position k))) (round : look ρ 193 = some (u c))
    (value : look ρ 210 = some a) :
    Live ((345,u (word f (position k)))::ρ)
      (Winner.first.operands (u (word f (position k))) (position k) c a) :=
  ⟨rfl,mask,place,round,value,trivial⟩

/-- The first ballot followed by instructions 397 to 406. The lane leaves
with the first voting lane of its group as the winner. -/
theorem first_select {t : Id p} (hc : c+8 < 2^32) (h : Abs s 396 ρ)
    (mask : look ρ 190 = some (u (255*2^position k)))
    (place : look ρ 188 = some (u (position k))) (round : look ρ 193 = some (u c))
    (value : look ρ 210 = some a) :
    let w := Lanes.first (Lanes.ballot f 8) 8
    ∃ y σ, Lane (machine p) t R M N (first.cast f (octet k) s) y blank ∧
      Abs y (if w = 8 then 2489 else 407) σ ∧
      (w < 8 → Live σ (Winner.first.results w c a)) ∧
      ∀ r, r < 345 ∨ 355 < r → look σ r = look ρ r := by
  intro w
  have e : Winner.winner (word f (position k)) (position k) = w := winner_word f _
  obtain ⟨y,σ,run,abs,live,keep⟩ := Winner.word₁ (P := machine p) (t := t) (R := R) (M := M)
    (N := N) (word f (position k)) (Entry.code t) (Entry.window t) (position_le k) hc
    (first_abs h f k) (first_operands mask place round value)
  rw [e] at abs live
  refine ⟨y,σ,run,abs,live,fun r hr => ?_⟩
  rw [keep r (by omega)]
  exact White.Entry.look_skip (by omega)

/-! ## The ballot at instruction 2854 -/

theorem second_ready (safe : s.fault = false) (line : s.pc = 2854)
    (flag : s.regs 2552 = some (f l).toNat) (full : s.regs 190 = some (255*2^position k)) :
    second.Ready f (octet k) l s :=
  ⟨safe,line,flag,full⟩

/-- The raw facts of the second ballot from a symbolic state. -/
theorem second_ready_abs (h : Abs s 2854 ρ) (flag : look ρ 2552 = some b)
    (vote : b.toNat = (f l).toNat) (full : look ρ 190 = some (u (255*2^position k))) :
    second.Ready f (octet k) l s :=
  Site.Ready.ofAbs (v := second) h flag vote full

/-- The lane after the second ballot. Register 2553 holds the word of the group. -/
theorem second_cast (h : second.Ready f (octet k) l s) :
    (second.cast f (octet k) s).fault = false ∧ (second.cast f (octet k) s).pc = 2855 ∧
      (second.cast f (octet k) s).regs 2553 = some (word f (position k)) ∧
      ∀ r, r ≠ 2553 → (second.cast f (octet k) s).regs r = s.regs r :=
  h.cast

/-- The symbolic state after the second ballot keeps every listed register. -/
theorem second_abs (h : Abs s 2854 ρ) (f : ℕ → Bool) (k : ℕ) :
    Abs (second.cast f (octet k) s) 2855 ((2553,u (word f (position k)))::ρ) :=
  Site.cast_abs (v := second) h f (octet k)

theorem second_lane {t : Id p} (ht : group k t)
    (h : second.Ready f (octet k) (Entry.lane t) s) :
    Exchange .octet ((machine p).env t) s (offers (octet k) 2854 f)
      (second.cast f (octet k) s) :=
  lane second_code ht h

theorem second_octets (hk : k < 8*p.blocks)
    (ready : ∀ t : Id p, group k t → second.Ready f (octet k) (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (group k) 1 blank blank x (after second f (octet k) x) :=
  octets second_code hk ready

/-- The operands of the second winner selection after the second ballot. -/
theorem second_operands (mask : look ρ 190 = some (u (255*2^position k)))
    (place : look ρ 188 = some (u (position k))) (round : look ρ 193 = some (u c))
    (value : look ρ 2402 = some a) :
    Live ((2553,u (word f (position k)))::ρ)
      (Winner.second.operands (u (word f (position k))) (position k) c a) :=
  ⟨rfl,mask,place,round,value,trivial⟩

/-- The second ballot followed by instructions 2855 to 2864. The lane leaves
with the first voting lane of its group as the winner. -/
theorem second_select {t : Id p} (hc : c+8 < 2^32) (h : Abs s 2854 ρ)
    (mask : look ρ 190 = some (u (255*2^position k)))
    (place : look ρ 188 = some (u (position k))) (round : look ρ 193 = some (u c))
    (value : look ρ 2402 = some a) :
    let w := Lanes.first (Lanes.ballot f 8) 8
    ∃ y σ, Lane (machine p) t R M N (second.cast f (octet k) s) y blank ∧
      Abs y (if w = 8 then 4955 else 2865) σ ∧
      (w < 8 → Live σ (Winner.second.results w c a)) ∧
      ∀ r, r < 2553 ∨ 2563 < r → look σ r = look ρ r := by
  intro w
  have e : Winner.winner (word f (position k)) (position k) = w := winner_word f _
  obtain ⟨y,σ,run,abs,live,keep⟩ := Winner.word₂ (P := machine p) (t := t) (R := R) (M := M)
    (N := N) (word f (position k)) (Entry.code t) (Entry.window t) (position_le k) hc
    (second_abs h f k) (second_operands mask place round value)
  rw [e] at abs live
  refine ⟨y,σ,run,abs,live,fun r hr => ?_⟩
  rw [keep r (by omega)]
  exact White.Entry.look_skip (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
