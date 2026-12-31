import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite
import SigabaNeoStd.GPU.PTX.Block.Octet
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerIndex

/-!
# Eight-lane ballots of gadget_kernel

A ballot of `GadgetStream::sample` runs under the member mask `255 << g` of
one octet of the physical warp, where `g = 8*G` is the position of octet `G`.
Only the eight lanes of the octet meet. Lane `l` of the octet votes `f l`,
and every lane receives the same word `word f g`: the eight votes shifted to
the position of the octet inside the hardware warp, with no bit outside it.

The statements start from raw register facts of one lane and do not fix the
machine. `voted` continues a group of lanes through the ballot, and `collect`
joins the lanes of a group for any proof that the group covers its octet.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The word of a ballot -/

/-- The vote of each physical lane when lane `l` of every octet votes `f l`. -/
def votes (f : ℕ → Bool) : Warp.Value := fun k => (f (k.val%8)).toNat

/-- The offers of octet `G` whose lane `l` votes `f l` at instruction `pc`.
The other three octets are absent. -/
def offers (G : Fin 4) (pc : ℕ) (f : ℕ → Bool) : Offers := Warp.sendAt G pc (votes f)

/-- The ballot word of the octet at position `g`: bit `g+l` equals `f l` for
the eight lanes and every other bit is clear. -/
def word (f : ℕ → Bool) (g : ℕ) : ℕ := Lanes.ballot f 8 <<< g

variable {f f' : ℕ → Bool} {g j : ℕ} {G : Fin 4}

theorem word_bit (f : ℕ → Bool) (g i : ℕ) :
    (word f g).testBit i = (decide (g ≤ i ∧ i < g+8) && f (i-g)) := by
  rw [word,Nat.testBit_shiftLeft]
  by_cases hl : g ≤ i
  · by_cases hu : i < g+8
    · rw [Lanes.ballot_bit f 8 _ (by omega : i-g < 8),decide_eq_true hl,
        decide_eq_true (⟨hl,hu⟩ : g ≤ i ∧ i < g+8)]
    · have lt : Lanes.ballot f 8 < 2^(i-g) :=
        (Lanes.ballot_bound f 8).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow lt,decide_eq_false (fun h : g ≤ i ∧ i < g+8 => hu h.2),
        Bool.and_false,Bool.false_and]
  · rw [decide_eq_false hl,decide_eq_false (fun h : g ≤ i ∧ i < g+8 => hl h.1),
      Bool.false_and,Bool.false_and]

/-- Bit `g+l` of the word is the vote of lane `l`. -/
theorem word_lane (f : ℕ → Bool) (g : ℕ) {l : ℕ} (hl : l < 8) :
    (word f g).testBit (g+l) = f l := by
  rw [word_bit,decide_eq_true (by omega : g ≤ g+l ∧ g+l < g+8),Nat.add_sub_cancel_left]
  rfl

theorem word_lt (f : ℕ → Bool) (hg : g+8 ≤ 32) : word f g < 2^32 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [word_bit,decide_eq_false (by omega : ¬(g ≤ i ∧ i < g+8)),Bool.false_and]

/-- The word depends only on the votes of the eight lanes. -/
theorem word_congr (g : ℕ) (h : ∀ l < 8, f l = f' l) : word f g = word f' g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word_bit,word_bit]
  by_cases hi : g ≤ i ∧ i < g+8
  · rw [h _ (by omega)]
  · rw [decide_eq_false hi,Bool.false_and,Bool.false_and]

/-- The `and.b32` with the mask of the group does not change the word. -/
theorem masked_word (f : ℕ → Bool) (g : ℕ) : Winner.masked (word f g) g = word f g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Winner.masked_bit,word_bit]
  by_cases hi : g ≤ i ∧ i < g+8
  · rw [decide_eq_true hi,Bool.and_true]
  · rw [decide_eq_false hi,Bool.false_and,Bool.false_and]

/-- The compiled winner of the word is the first voting lane of the group. -/
theorem winner_word (f : ℕ → Bool) (g : ℕ) :
    Winner.winner (word f g) g = Lanes.first (Lanes.ballot f 8) 8 := by
  rw [Winner.winner,word,Nat.shiftLeft_shiftRight]

/-- The winner in terms of the votes: no earlier lane votes and the winner
itself votes unless it is 8. -/
theorem winner_spec (f : ℕ → Bool) (g : ℕ) :
    Winner.winner (word f g) g ≤ 8 ∧
      (∀ l < Winner.winner (word f g) g, f l = false) ∧
      (Winner.winner (word f g) g < 8 → f (Winner.winner (word f g) g) = true) := by
  obtain ⟨le,low,hit⟩ := Winner.winner_spec (word f g) g
  refine ⟨le,fun l hl => ?_,fun h => ?_⟩
  · rw [← word_lane f g (by omega : l < 8)]
    exact low l hl
  · rw [← word_lane f g h]
    exact hit h

/-- The winner is lane `j` once `j` votes and no earlier lane does, and it is
8 once no lane votes. -/
theorem winner_unique (hj : j ≤ 8) (low : ∀ l < j, f l = false) (hit : j < 8 → f j = true) :
    Winner.winner (word f g) g = j :=
  Winner.winner_unique hj (fun l hl => (word_lane f g (by omega)).trans (low l hl))
    (fun h => (word_lane f g h).trans (hit h))

/-- When every lane of the group votes exactly on an active probe, the
compiled winner is the winner of the lane model. -/
theorem winner_slot (c : Lanes.Cursor) {ε : ENNReal} {m : ℕ} {trial : PMF (Option ℤ)}
    (slot : SigabaNeo.Lattices.Trapdoor.MP12.Stream.Slot ε m trial) (g : ℕ)
    (h : ∀ l < 8, f l = Lanes.active (Lanes.probe c slot l)) :
    Winner.winner (word f g) g = Lanes.winner c slot := by
  rw [word_congr g h,winner_word]
  rfl

theorem vote_offers (G : Fin 4) (pc : ℕ) (f : ℕ → Bool) (j : ℕ) :
    Lanes.vote (offers G pc f) j = (decide (j/8 = G.val) && f (j%8)) := by
  rw [Lanes.vote]
  by_cases hj : j < 32
  · rw [dite_eq_left hj]
    by_cases hG : j/8 = G.val
    · cases h : f (j%8) <;> simp [offers,Warp.sendAt,votes,hG,h]
    · simp [offers,Warp.sendAt,hG]
  · rw [dite_eq_right hj,decide_eq_false (by omega : ¬j/8 = G.val),Bool.false_and]

/-- The ballot instruction of octet `G` returns the word at position `8*G`. -/
theorem voteOf_offers (G : Fin 4) (pc : ℕ) (f : ℕ → Bool) :
    voteOf .ballot (offers G pc f) = word f (G.val*8) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Winner.vote_bit,vote_offers,word_bit]
  by_cases hj : G.val*8 ≤ j ∧ j < G.val*8+8
  · rw [decide_eq_true hj,decide_eq_true (by omega : j/8 = G.val),
      show j%8 = j-G.val*8 by omega]
  · rw [decide_eq_false hj,decide_eq_false (by omega : ¬j/8 = G.val),Bool.false_and,
      Bool.false_and]

/-! ## One lane at the ballot -/

/-- A ballot instruction: its index, the predicate register, the mask register
and the destination register. -/
structure Site where
  pc : ℕ
  flag : Reg
  full : Reg
  dst : Reg

namespace Site

/-- The ballot reads the predicate without negation. -/
def Code (v : Site) (C : List PInstr) : Prop :=
  C[v.pc]? = some (none,.vote .ballot v.dst (.reg v.flag) false (.reg v.full))

/-- The raw registers of lane `l` of octet `G` before the ballot. The mask
register holds `255 << 8*G`. -/
structure Ready (v : Site) (f : ℕ → Bool) (G : Fin 4) (l : ℕ) (s : Thread) : Prop where
  safe : s.fault = false
  line : s.pc = v.pc
  flag : s.regs v.flag = some (f l).toNat
  full : s.regs v.full = some (255*2^(G.val*8))

/-- The lane after the ballot. -/
def cast (v : Site) (f : ℕ → Bool) (G : Fin 4) (s : Thread) : Thread :=
  Block.resume (s.set v.dst (word f (G.val*8)))

variable {v : Site} {l : ℕ} {s : Thread} {e : Env Reg Loc} {ρ : SymRegs}

theorem cast_fault (v : Site) (f : ℕ → Bool) (G : Fin 4) (s : Thread) :
    (v.cast f G s).fault = s.fault := rfl

theorem cast_pc (v : Site) (f : ℕ → Bool) (G : Fin 4) (s : Thread) :
    (v.cast f G s).pc = s.pc+1 := rfl

theorem cast_dst (v : Site) (f : ℕ → Bool) (G : Fin 4) (s : Thread) :
    (v.cast f G s).regs v.dst = some (word f (G.val*8)) := by
  simp [cast,Block.resume,TState.set,TState.adv]

theorem cast_keep (f : ℕ → Bool) (G : Fin 4) (s : Thread) {r : Reg} (hr : r ≠ v.dst) :
    (v.cast f G s).regs r = s.regs r := by
  simp [cast,Block.resume,TState.set,TState.adv,hr]

/-- Everything the ballot leaves in a lane: no fault, the next instruction, the
word in the destination and every other register as before. -/
theorem Ready.cast (h : v.Ready f G l s) :
    (v.cast f G s).fault = false ∧ (v.cast f G s).pc = v.pc+1 ∧
      (v.cast f G s).regs v.dst = some (word f (G.val*8)) ∧
      ∀ r, r ≠ v.dst → (v.cast f G s).regs r = s.regs r :=
  ⟨h.safe,congrArg (·+1) h.line,cast_dst v f G s,fun _ => cast_keep f G s⟩

/-- The raw register facts from a symbolic state that lists the predicate
and the mask. -/
theorem Ready.ofAbs (h : Abs s v.pc ρ) {b : UInt64} (flag : look ρ v.flag = some b)
    (vote : b.toNat = (f l).toNat) (full : look ρ v.full = some (u (255*2^(G.val*8)))) :
    v.Ready f G l s := by
  have pow : 2^(G.val*8) ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [h.2.2 _ _ flag,vote]
  · rw [h.2.2 _ _ full,toNat_ofNat_lt (by omega)]

/-- The symbolic state after the ballot lists the word in the destination
and keeps every listed register. -/
theorem cast_abs (h : Abs s v.pc ρ) (f : ℕ → Bool) (G : Fin 4) :
    Abs (v.cast f G s) (v.pc+1) ((v.dst,u (word f (G.val*8)))::ρ) := by
  have a := h.set v.dst (u (word f (G.val*8)))
  rw [toNat_ofNat_lt ((word_lt f (by omega)).trans (by decide))] at a
  exact ⟨a.1,a.2.1,a.2.2⟩

/-- The exchange of one lane, from its raw registers. The lane sits at
position `l` of octet `G` of its physical warp. -/
theorem Ready.exchange (h : v.Ready f G l s) (code : v.Code e.code) (hl : l < 8)
    (lane : e.lane.val = G.val*8+l) :
    Exchange .octet e s (offers G v.pc f) (v.cast f G s) := by
  have hg : e.lane.val/8 = G.val := by omega
  have hv : votes f e.lane = (f l).toNat := by
    rw [votes,show e.lane.val%8 = l by omega]
  have hc : e.code[s.pc]? =
      some (none,.vote .ballot v.dst (.reg v.flag) false (.reg v.full)) := by
    rw [h.line]
    exact code
  have pow : 2^(G.val*8) ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨h.safe,?_,Warp.sendAt.absent _ hg,?_,?_⟩
  · rw [reached,hc]
    simp only [TState.val,h.full,Option.map_some]
    refine congrArg some ?_
    rw [Nat.mod_eq_of_lt (by omega)]
    change _ = 255*2^(8*(e.lane.val/8))
    rw [hg,Nat.mul_comm 8]
  · cases hf : f l <;>
      simp [offered,h.line,show e.code[v.pc]? = _ from code,TState.val,h.flag,offers,
        Warp.sendAt,hg,hv,hf]
  · have ok : MeetOk s (offers G v.pc f) = true := Warp.sendAt.ok G _ h.line
    simp [exchangeStep,octetStep,guard,hc,ok,voteOf_offers,Site.cast]

end Site

/-! ## A group at the ballot -/

variable {T : Type} {P : Machine T} {grp : T → Prop} {x : State T} {v : Site}
  {C : List PInstr} {R W : Loc → Prop} {M N : Mem} {H : T → Thread → Prop} {pos : T → ℕ}

/-- Every lane after the ballot, with the memory unchanged. -/
def after (v : Site) (f : ℕ → Bool) (G : Fin 4) (x : State T) : State T :=
  ⟨fun t => v.cast f G (x.thread t),x.mem⟩

/-- All lanes of an octet take the ballot in one step. Lane `t` sits at
position `pos t` of octet `G` and votes `f (pos t)`. -/
theorem spec (cover : Cover P grp .octet) (code : ∀ t, grp t → v.Code (P.env t).code)
    (below : ∀ t, grp t → pos t < 8)
    (lane : ∀ t, grp t → (P.env t).lane.val = G.val*8+pos t)
    (ready : ∀ t, grp t → v.Ready f G (pos t) (x.thread t)) :
    Spec P grp 1 blank blank x (after v f G x) :=
  exchange cover fun t ht => (ready t ht).exchange (code t ht) (below t ht) (lane t ht)

/-- The local states of a lane after the ballot. -/
def Voted (v : Site) (f : ℕ → Bool) (G : Fin 4) (H : T → Thread → Prop) (t : T)
    (z : Thread) : Prop :=
  ∃ s, H t s ∧ z = v.cast f G s

theorem Voted.finite {t : T} (h : Set.Finite {s | H t s}) :
    Set.Finite {z | Voted v f G H t z} := by
  refine (h.image (v.cast f G)).subset ?_
  rintro z ⟨s,hs,rfl⟩
  exact ⟨s,hs,rfl⟩

/-- Continue an octet that stops at the ballot in finitely many local states.
Every lane of every schedule ends in the ballot of one of its own earlier
states. -/
theorem voted [Fintype T] (pre : Choice.Run P grp 1 R W x M H)
    (finite : ∀ t, grp t → Set.Finite {s | H t s})
    (cover : Cover P grp .octet) (code : ∀ t, grp t → v.Code (P.env t).code)
    (below : ∀ t, grp t → pos t < 8)
    (lane : ∀ t, grp t → (P.env t).lane.val = G.val*8+pos t)
    (ready : ∀ t s, grp t → H t s → v.Ready f G (pos t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = M l) :
    Choice.Run P grp 1 R W x M (Voted v f G H) := by
  have tail (y : T → Thread) (hy : ∀ t, grp t → H t (y t)) :
      Choice.Run P grp 1 R blank ⟨y,M⟩ M (Voted v f G H) :=
    (Choice.Run.ofSpec (spec (x := ⟨y,M⟩) cover code below lane
      fun t ht => ready t _ ht (hy t ht))
      (fun t ht => ⟨y t,hy t ht,rfl⟩) (fun _ _ => rfl)).inputs (fun _ k => k.elim)
  simpa only [blank,or_false] using
    pre.then finite tail start (fun _ _ _ => rfl)

/-- Join the divergent paths of the eight lanes and issue their common
ballot. Retain a finite set of local states for the continuation. The proof
that the group covers its octet is a parameter. -/
theorem collect [Fintype T] (cover : Cover P grp .octet)
    (code : ∀ t, grp t → v.Code (P.env t).code)
    (below : ∀ t, grp t → pos t < 8)
    (lane : ∀ t, grp t → (P.env t).lane.val = G.val*8+pos t)
    (rd wr : T → Loc → Prop)
    (inputs : ∀ t, grp t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, grp t ∧ wr t l)
    (free : ∀ t u, grp t → grp u → ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, grp t → Choice.FiniteLane P t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, grp t → H t s → v.Ready f G (pos t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : T → Thread → Prop, (∀ t, grp t → Set.Finite {s | F t s}) ∧
      (∀ t s, grp t → F t s → Voted v f G H t s) ∧
      Choice.Run P grp 1 R W x N F := by
  obtain ⟨K,fin,sub,pre⟩ := Choice.FiniteLane.collect (H := H) (x := x)
    cover rd wr inputs outputs free go
    (fun t s ht h => ((ready t s ht h).exchange (code t ht) (below t ht) (lane t ht)).site)
  refine ⟨Voted v f G K,fun t ht => Voted.finite (fin t ht),?_,?_⟩
  · rintro t _ ht ⟨s,h,rfl⟩
    exact ⟨s,sub _ _ ht h,rfl⟩
  · exact voted pre fin cover code below lane
      (fun t s ht h => ready t s ht (sub _ _ ht h)) start

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Ballot
