import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite
import SigabaNeoStd.GPU.PTX.Block.Octet
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ballots

/-!
# Index shuffles of one octet of gadget_kernel

`GadgetStream::sample` broadcasts a register of the winning lane to the eight
lanes of its coefficient with `__shfl_sync(mask, x, winner, 8)`. The compiled
instruction is `shfl.sync.idx` under the member mask `255 << 8*q` of octet `q`
of the physical warp, with the control word 6175.

Slot `l` of the octet offers the low 32 bits of `f l`, and every lane holds
the same index `w` below 8. After the exchange each lane has `f w % 2^32` in
the destination register and 1 in the predicate register. No other register
changes.

The statements start from raw register facts of one lane and do not fix the
width of a block. `moved` continues a group of lanes through the shuffle.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor (Lanes.broadcast)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The offers of an octet -/

/-- The offers of octet `q` whose slot `l` sends `f l` at instruction `pc`.
The other octets of the warp are absent. -/
def offers (pc q : ℕ) (f : ℕ → ℕ) : Offers :=
  fun j => if j.val/8 = q then some ⟨pc,f (j.val%8) % 2^32⟩ else none

/-- The member mask of octet `q`. -/
def member (q : ℕ) : ℕ := 255*2^(8*q)

theorem member_lt {q : ℕ} (hq : q < 4) : member q < 2^32 := by
  have pow : 2^(8*q) ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [member]
  omega

/-- The mask `255 << g` of the group at position `g = 8*q` of its warp. -/
theorem member_eq (q : ℕ) : member q = Lanes.mask (q*8) := by
  rw [member,Lanes.mask,Nat.shiftLeft_eq,Nat.mul_comm q 8]
  rfl

/-! ## One lane at the shuffle -/

/-- An index shuffle: its instruction, the source, index, control and mask
registers, and the destination and predicate registers. -/
structure Site where
  pc : ℕ
  src : Reg
  idx : Reg
  ctl : Reg
  mask : Reg
  dst : Reg
  flag : Reg

namespace Site

def Code (v : Site) (C : List PInstr) : Prop :=
  C[v.pc]? = some (none,.shfl .idx v.dst v.flag (.reg v.src) (.reg v.idx) (.reg v.ctl)
    (.reg v.mask))

/-- The raw registers of slot `l` of octet `q` before the shuffle. -/
structure Ready (v : Site) (f : ℕ → ℕ) (w q l : ℕ) (s : Thread) : Prop where
  safe : s.fault = false
  line : s.pc = v.pc
  src : s.regs v.src = some (f l)
  idx : s.regs v.idx = some w
  ctl : s.regs v.ctl = some 6175
  mask : s.regs v.mask = some (member q)

/-- The lane after the shuffle. -/
def cast (v : Site) (f : ℕ → ℕ) (w : ℕ) (s : Thread) : Thread :=
  Block.resume ((s.set v.dst (f w % 2^32)).set v.flag 1)

variable {v : Site} {f : ℕ → ℕ} {w q l : ℕ} {s : Thread} {e : Env Reg Loc}

theorem cast_fault (v : Site) (f : ℕ → ℕ) (w : ℕ) (s : Thread) :
    (v.cast f w s).fault = s.fault := rfl

theorem cast_pc (v : Site) (f : ℕ → ℕ) (w : ℕ) (s : Thread) : (v.cast f w s).pc = s.pc+1 := rfl

theorem cast_flag (v : Site) (f : ℕ → ℕ) (w : ℕ) (s : Thread) :
    (v.cast f w s).regs v.flag = some 1 := by
  simp [cast,Block.resume,TState.set,TState.adv]

theorem cast_dst (f : ℕ → ℕ) (w : ℕ) (s : Thread) (ne : v.dst ≠ v.flag) :
    (v.cast f w s).regs v.dst = some (f w % 2^32) := by
  simp [cast,Block.resume,TState.set,TState.adv,ne]

theorem cast_keep (f : ℕ → ℕ) (w : ℕ) (s : Thread) {r : Reg} (hd : r ≠ v.dst)
    (hp : r ≠ v.flag) : (v.cast f w s).regs r = s.regs r := by
  simp [cast,Block.resume,TState.set,TState.adv,hd,hp]

/-- Everything the shuffle leaves in a lane: no fault, the next instruction,
the word of slot `w` in the destination, a true predicate and every other
register as before. -/
theorem Ready.cast (h : v.Ready f w q l s) (ne : v.dst ≠ v.flag) :
    (v.cast f w s).fault = false ∧ (v.cast f w s).pc = v.pc+1 ∧
      (v.cast f w s).regs v.dst = some (f w % 2^32) ∧
      (v.cast f w s).regs v.flag = some 1 ∧
      ∀ r, r ≠ v.dst → r ≠ v.flag → (v.cast f w s).regs r = s.regs r :=
  ⟨h.safe,congrArg (·+1) h.line,cast_dst f w s ne,cast_flag v f w s,fun _ => cast_keep f w s⟩

/-- A source below `2^32` arrives unchanged. -/
theorem Ready.cast_word (_ : v.Ready f w q l s) (ne : v.dst ≠ v.flag) (hf : f w < 2^32) :
    (v.cast f w s).regs v.dst = some (f w) := by
  rw [cast_dst f w s ne,Nat.mod_eq_of_lt hf]

theorem offers_ok (pc q : ℕ) (f : ℕ → ℕ) (hs : s.pc = pc) : MeetOk s (offers pc q f) = true := by
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro k _
  by_cases hk : k.val/8 = q <;> simp [offers,hk,hs]

/-- The exchange of one lane, from its raw registers. The lane is slot `l` of
octet `q` of its physical warp. -/
theorem Ready.exchange (h : v.Ready f w q l s) (code : v.Code e.code) (hq : q < 4)
    (hl : l < 8) (hw : w < 8) (lane : e.lane.val = q*8+l) :
    Exchange .octet e s (offers v.pc q f) (v.cast f w s) := by
  have hg : e.lane.val/8 = q := by omega
  have hm : e.lane.val%8 = l := by omega
  have hc : e.code[v.pc]? = _ := code
  refine ⟨h.safe,?_,?_,?_,?_⟩
  · rw [reached,h.line,hc]
    simp only [TState.val,h.mask,Option.map_some]
    rw [Nat.mod_eq_of_lt (member_lt hq),Span.mask,hg,member]
  · intro k hk
    simp only [Span.includes,hg] at hk
    simp [offers,hk]
  · exact ⟨⟨v.pc,f l % 2^32⟩,by simp [offered,h.line,hc,TState.val,h.src],
      by simp [offers,hg,hm]⟩
  · have ok := offers_ok v.pc q f h.line
    have pick := Lanes.broadcast ⟨q,hq⟩ ⟨l,hl⟩ ⟨w,hw⟩
    simp only [← lane] at pick
    have at_q : (q*8+w)%32/8 = q := by omega
    have at_w : w%8 = w := Nat.mod_eq_of_lt hw
    simp only [exchangeStep,octetStep,h.line,hc,ok,TState.val,h.idx,h.ctl]
    simp [guard,pick,offers,at_q]
    rw [at_w]
    rfl

/-! ### Symbolic register banks -/

/-- The registers that the shuffle reads, as a symbolic bank. -/
def operands (v : Site) (a : UInt64) (w q : ℕ) : SymRegs :=
  [(v.src,a),(v.idx,UInt64.ofNat w),(v.ctl,6175),(v.mask,UInt64.ofNat (member q))]

/-- A lane that holds the operands is ready. -/
theorem Ready.ofAbs {ρ : SymRegs} {a : UInt64} (h : Abs s v.pc ρ)
    (live : Live ρ (v.operands a w q)) (ha : a.toNat = f l) (hw : w < 8) (hq : q < 4) :
    v.Ready f w q l s := by
  obtain ⟨src,idx,ctl,mask,-⟩ := live
  have small : member q < 2^64 := (member_lt hq).trans (by decide)
  refine ⟨h.1,h.2.1,?_,?_,?_,?_⟩
  · rw [h.2.2 _ _ src,ha]
  · rw [h.2.2 _ _ idx,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  · rw [h.2.2 _ _ ctl]
    rfl
  · rw [h.2.2 _ _ mask,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small]

/-- The bank after the shuffle: the word of slot `w`, a true predicate and
every earlier entry. -/
theorem cast_abs {ρ : SymRegs} {pc : ℕ} (f : ℕ → ℕ) (w : ℕ) (h : Abs s pc ρ) :
    Abs (v.cast f w s) (pc+1) ((v.flag,1) :: (v.dst,UInt64.ofNat (f w % 2^32)) :: ρ) := by
  refine ⟨h.1,congrArg (·+1) h.2.1,fun r y hy => ?_⟩
  have word : (UInt64.ofNat (f w % 2^32)).toNat = f w % 2^32 := by
    rw [UInt64.toNat_ofNat']
    omega
  unfold look at hy
  cases hp : Nat.beq v.flag r <;> rw [hp] at hy
  · have np : r ≠ v.flag := fun e => by subst e; simp at hp
    unfold look at hy
    cases hd : Nat.beq v.dst r <;> rw [hd] at hy
    · have nd : r ≠ v.dst := fun e => by subst e; simp at hd
      rw [cast_keep f w s nd np]
      exact h.2.2 r y hy
    · obtain rfl := Nat.eq_of_beq_eq_true hd
      cases hy
      rw [cast_dst f w s np,word]
  · obtain rfl := Nat.eq_of_beq_eq_true hp
    cases hy
    exact cast_flag v f w s

end Site

/-! ## A group at the shuffle -/

variable {T : Type} {P : Machine T} {g : T → Prop} {x : State T} {v : Site}
  {f : ℕ → ℕ} {w q : ℕ} {slot : T → ℕ} {R W : Loc → Prop} {M N : Mem}
  {H : T → Thread → Prop}

/-- The place of every thread of a group: slot `slot t` of octet `q`. -/
def Placed (P : Machine T) (g : T → Prop) (q : ℕ) (slot : T → ℕ) : Prop :=
  ∀ t, g t → slot t < 8 ∧ (P.env t).lane.val = q*8+slot t

/-- Every lane after the shuffle, with the memory unchanged. -/
def after (v : Site) (f : ℕ → ℕ) (w : ℕ) (x : State T) : State T :=
  ⟨fun t => v.cast f w (x.thread t),x.mem⟩

/-- All lanes of an octet take the shuffle in one step. -/
theorem spec (cover : Cover P g .octet) (code : ∀ t, g t → v.Code (P.env t).code)
    (hq : q < 4) (hw : w < 8) (place : Placed P g q slot)
    (ready : ∀ t, g t → v.Ready f w q (slot t) (x.thread t)) :
    Spec P g 1 blank blank x (after v f w x) :=
  exchange cover fun t ht =>
    (ready t ht).exchange (code t ht) hq (place t ht).1 hw (place t ht).2

/-- The local states of a lane after the shuffle. -/
def Moved (v : Site) (f : ℕ → ℕ) (w : ℕ) (H : T → Thread → Prop) (t : T) (z : Thread) : Prop :=
  ∃ s, H t s ∧ z = v.cast f w s

theorem Moved.finite {t : T} (h : Set.Finite {s | H t s}) :
    Set.Finite {z | Moved v f w H t z} := by
  refine (h.image (v.cast f w)).subset ?_
  rintro z ⟨s,hs,rfl⟩
  exact ⟨s,hs,rfl⟩

theorem Moved.mono {J : T → Thread → Prop} (sub : ∀ t s, g t → H t s → J t s) {t : T}
    {z : Thread} (ht : g t) (h : Moved v f w H t z) : Moved v f w J t z := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s,sub t s ht hs,rfl⟩

/-- Continue an octet that stops at the shuffle in finitely many local states.
Every lane of every schedule ends in the shuffle of one of its own earlier
states. -/
theorem moved [Fintype T] (pre : Choice.Run P g 1 R W x M H)
    (finite : ∀ t, g t → Set.Finite {s | H t s})
    (cover : Cover P g .octet) (code : ∀ t, g t → v.Code (P.env t).code)
    (hq : q < 4) (hw : w < 8) (place : Placed P g q slot)
    (ready : ∀ t s, g t → H t s → v.Ready f w q (slot t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = M l) :
    Choice.Run P g 1 R W x M (Moved v f w H) := by
  have tail (y : T → Thread) (hy : ∀ t, g t → H t (y t)) :
      Choice.Run P g 1 R blank ⟨y,M⟩ M (Moved v f w H) :=
    (Choice.Run.ofSpec
      (spec (x := ⟨y,M⟩) cover code hq hw place fun t ht => ready t _ ht (hy t ht))
      (fun t ht => ⟨y t,hy t ht,rfl⟩) (fun _ _ => rfl)).inputs (fun _ k => k.elim)
  simpa only [blank,or_false] using
    pre.then finite tail start (fun _ _ _ => rfl)

/-- Join the divergent paths of the eight lanes and issue their common
shuffle. Retain a finite set of local states for the continuation. -/
theorem collect [Fintype T] (cover : Cover P g .octet)
    (code : ∀ t, g t → v.Code (P.env t).code)
    (hq : q < 4) (hw : w < 8) (place : Placed P g q slot)
    (rd wr : T → Loc → Prop)
    (inputs : ∀ t, g t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t u, g t → g u → ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, g t → Choice.FiniteLane P t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, g t → H t s → v.Ready f w q (slot t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : T → Thread → Prop, (∀ t, g t → Set.Finite {s | F t s}) ∧
      (∀ t s, g t → F t s → Moved v f w H t s) ∧ Choice.Run P g 1 R W x N F := by
  obtain ⟨G,fin,sub,pre⟩ := Choice.FiniteLane.collect (H := H) (x := x)
    cover rd wr inputs outputs free go
    (fun t s ht h =>
      ((ready t s ht h).exchange (code t ht) hq (place t ht).1 hw (place t ht).2).site)
  exact ⟨Moved v f w G,fun t ht => Moved.finite (fin t ht),
    fun t s ht h => h.mono sub ht,
    moved pre fin cover code hq hw place (fun t s ht h => ready t s ht (sub _ _ ht h)) start⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Shuffle
