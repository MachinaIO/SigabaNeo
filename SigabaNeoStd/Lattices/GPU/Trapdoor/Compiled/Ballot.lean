import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite
import SigabaNeoStd.GPU.PTX.Block.Shuffle
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot

/-!
# Full-warp ballots of the Gaussian samplers

A ballot reads a Boolean predicate of every lane under the full member mask and
leaves the same 32-bit word in the destination register of each lane. The word
has the bit of lane `k` set exactly when `f k` holds, so a population count of
its low `j` bits ranks lane `j` among the voting lanes.

The statements start from raw register facts of one lane and do not fix the
width of a block. `voted` continues a group of lanes through the ballot.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ballot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor (Lanes.ballot Lanes.vote Lanes.rank)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The word of a ballot -/

/-- The offers of a warp whose lane `k` votes `f k` at instruction `pc`. -/
def offers (pc : ℕ) (f : ℕ → Bool) : Offers := fun k => some ⟨pc,(f k.val).toNat⟩

/-- The ballot word, with bit `k` equal to `f k` for the 32 lanes. -/
def mask (f : ℕ → Bool) : ℕ := Lanes.ballot f 32

theorem vote_offers (pc : ℕ) (f : ℕ → Bool) {j : ℕ} (hj : j < 32) :
    Lanes.vote (offers pc f) j = f j := by
  rw [Lanes.vote,dite_eq_left hj]
  cases h : f j <;> simp [offers,h]

theorem mask_bit (f : ℕ → Bool) {j : ℕ} (hj : j < 32) : (mask f).testBit j = f j :=
  Lanes.ballot_bit f 32 j hj

theorem mask_lt (f : ℕ → Bool) : mask f < 2^32 := Lanes.ballot_bound f 32

/-- The ballot instruction returns the word of the predicate. -/
theorem voteOf_offers (pc : ℕ) (f : ℕ → Bool) : voteOf .ballot (offers pc f) = mask f := by
  rw [Lanes.vote_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 32
  · rw [Lanes.ballot_bit _ _ _ hj,mask_bit f hj,vote_offers pc f hj]
  · have h (g : ℕ → Bool) : (Lanes.ballot g 32).testBit j = false :=
      Nat.testBit_lt_two_pow ((Lanes.ballot_bound g 32).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h,mask,h]

/-- The population count of the bits below lane `j` counts the earlier voting lanes. -/
theorem rank_eq (f : ℕ → Bool) {j : ℕ} (hj : j ≤ 32) :
    (AluOp.popc 32).apply [mask f &&& (2^j-1)] = ((List.range j).filter f).length := by
  have h := Lanes.rank_eq (offers 0 f) hj
  rw [Lanes.rank,voteOf_offers] at h
  rw [h]
  refine congrArg List.length (List.filter_congr fun a ha => ?_)
  exact vote_offers 0 f ((List.mem_range.mp ha).trans_le hj)

/-- The population count of the whole word counts all voting lanes. -/
theorem total (f : ℕ → Bool) :
    (AluOp.popc 32).apply [mask f] = ((List.range 32).filter f).length := by
  have h := Lanes.total (offers 0 f)
  rw [voteOf_offers,Lanes.rank,voteOf_offers] at h
  rw [h]
  exact rank_eq f le_rfl

/-! ## One lane at the ballot -/

/-- A ballot site names its predicate, mask and destination. -/
structure Site where
  pc : ℕ
  flag : Reg
  full : Reg
  dst : Reg

namespace Site

/-- The ballot reads the predicate without negation. -/
def Code (v : Site) (C : List PInstr) : Prop :=
  C[v.pc]? = some (none,.vote .ballot v.dst (.reg v.flag) false (.reg v.full))

/-- The raw registers of lane `l` before the ballot. -/
structure Ready (v : Site) (f : ℕ → Bool) (l : ℕ) (s : Thread) : Prop where
  safe : s.fault = false
  line : s.pc = v.pc
  flag : s.regs v.flag = some (f l).toNat
  full : s.regs v.full = some 4294967295

/-- The lane after the ballot. -/
def cast (v : Site) (f : ℕ → Bool) (s : Thread) : Thread :=
  Block.resume (s.set v.dst (mask f))

variable {v : Site} {f : ℕ → Bool} {l : ℕ} {s : Thread} {e : Env Reg Loc}

theorem cast_fault (v : Site) (f : ℕ → Bool) (s : Thread) : (v.cast f s).fault = s.fault := rfl

theorem cast_pc (v : Site) (f : ℕ → Bool) (s : Thread) : (v.cast f s).pc = s.pc+1 := rfl

theorem cast_dst (v : Site) (f : ℕ → Bool) (s : Thread) :
    (v.cast f s).regs v.dst = some (mask f) := by
  simp [cast,Block.resume,TState.set,TState.adv]

theorem cast_keep (f : ℕ → Bool) (s : Thread) {r : Reg} (hr : r ≠ v.dst) :
    (v.cast f s).regs r = s.regs r := by
  simp [cast,Block.resume,TState.set,TState.adv,hr]

/-- The ballot leaves the next instruction, the
word in the destination and every other register as before. -/
theorem Ready.cast (h : v.Ready f l s) :
    (v.cast f s).fault = false ∧ (v.cast f s).pc = v.pc+1 ∧
      (v.cast f s).regs v.dst = some (mask f) ∧
      ∀ r, r ≠ v.dst → (v.cast f s).regs r = s.regs r :=
  ⟨h.safe,congrArg (·+1) h.line,cast_dst v f s,fun _ => cast_keep f s⟩

/-- The exchange of one lane, from its raw registers. -/
theorem Ready.exchange (h : v.Ready f l s) (code : v.Code e.code) (lane : e.lane.val = l) :
    Exchange .warp e s (offers v.pc f) (v.cast f s) := by
  subst lane
  let ρ : Warp.Bank := [(v.flag,fun k => (f k.val).toNat),(v.full,fun _ => 4294967295)]
  have held : Warp.Holds e s v.pc ρ := by
    refine ⟨h.safe,h.line,fun d x hx => ?_⟩
    simp only [ρ,Warp.find] at hx
    cases hd : Nat.beq v.flag d <;> rw [hd] at hx
    · cases hm : Nat.beq v.full d <;> rw [hm] at hx
      · cases hx
      · obtain rfl := Nat.eq_of_beq_eq_true hm
        cases hx
        exact h.full
    · obtain rfl := Nat.eq_of_beq_eq_true hd
      cases hx
      exact h.flag
  have same : Warp.send v.pc (Warp.predicate (fun k => (f k.val).toNat) false) = offers v.pc f := by
    funext k
    cases hk : f k.val <;> simp [Warp.send,Warp.predicate,offers,hk]
  have hm : Warp.find ρ v.full = some (fun _ => 4294967295) := by
    simp only [ρ,Warp.find]
    cases hd : Nat.beq v.flag v.full
    · rw [Nat.beq_refl]
      rfl
    · have eq := Nat.eq_of_beq_eq_true hd
      have a := h.flag
      rw [eq,h.full] at a
      cases hf : f e.lane.val <;> rw [hf] at a <;> cases a
  obtain ⟨z,ex,-⟩ := Warp.vote (mode := .ballot) (d := v.dst) (neg := false) held code
    (by simp only [ρ,Warp.find,Nat.beq_refl]; rfl) hm rfl
  rw [same] at ex
  have step : exchangeStep .warp e s (offers v.pc f) = some (v.cast f s) := by
    have ok : MeetOk s (offers v.pc f) = true := by
      rw [← same]
      exact Warp.send.ok _ _ h.line
    simp only [exchangeStep,fullStep,h.line,show e.code[v.pc]? = _ from code,Lachesis.step,
      Instr.step,h.safe,Guard.eval,TState.val,h.flag]
    simp [meetStep,Instr.mask,TState.val,h.full,ok,Lachesis.full,voteOf_offers]
    rfl
  exact ⟨ex.safe,ex.site,ex.absent,ex.send,step⟩

end Site

/-! ## A warp at the ballot -/

variable {T : Type} {P : Machine T} {g : T → Prop} {x : State T} {v : Site}
  {f : ℕ → Bool} {C : List PInstr} {R W : Loc → Prop} {M N : Mem}
  {H : T → Thread → Prop}

/-- Every lane after the ballot, with the memory unchanged. -/
def after (v : Site) (f : ℕ → Bool) (x : State T) : State T :=
  ⟨fun t => v.cast f (x.thread t),x.mem⟩

/-- All lanes of a warp take the ballot in one step. -/
theorem spec (cover : Cover P g .warp) (code : ∀ t, g t → v.Code (P.env t).code)
    (ready : ∀ t, g t → v.Ready f (P.env t).lane.val (x.thread t)) :
    Spec P g 1 blank blank x (after v f x) :=
  exchange cover fun t ht => (ready t ht).exchange (code t ht) rfl

/-- The local states of a lane after the ballot. -/
def Voted (v : Site) (f : ℕ → Bool) (H : T → Thread → Prop) (t : T) (z : Thread) : Prop :=
  ∃ s, H t s ∧ z = v.cast f s

theorem Voted.finite {t : T} (h : Set.Finite {s | H t s}) :
    Set.Finite {z | Voted v f H t z} := by
  refine (h.image (v.cast f)).subset ?_
  rintro z ⟨s,hs,rfl⟩
  exact ⟨s,hs,rfl⟩

/-- Continue a warp that stops at the ballot in finitely many local states. Every
lane of every schedule ends in the ballot of one of its own earlier states. -/
theorem voted [Fintype T] (pre : Choice.Run P g 1 R W x M H)
    (finite : ∀ t, g t → Set.Finite {s | H t s})
    (cover : Cover P g .warp) (code : ∀ t, g t → v.Code (P.env t).code)
    (ready : ∀ t s, g t → H t s → v.Ready f (P.env t).lane.val s)
    (start : ∀ l, R l → ¬W l → x.mem l = M l) :
    Choice.Run P g 1 R W x M (Voted v f H) := by
  have tail (y : T → Thread) (hy : ∀ t, g t → H t (y t)) :
      Choice.Run P g 1 R blank ⟨y,M⟩ M (Voted v f H) :=
    (Choice.Run.ofSpec (spec (x := ⟨y,M⟩) cover code fun t ht => ready t _ ht (hy t ht))
      (fun t ht => ⟨y t,hy t ht,rfl⟩) (fun _ _ => rfl)).inputs (fun _ k => k.elim)
  simpa only [blank,or_false] using
    pre.then finite tail start (fun _ _ _ => rfl)

theorem collect [Fintype T] (code : ∀ t, g t → v.Code (P.env t).code) (cover : Cover P g .warp)
    (rd wr : T → Loc → Prop)
    (inputs : ∀ t, g t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t u, g t → g u →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, g t →
      Choice.FiniteLane P t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, g t → H t s → v.Ready f (P.env t).lane.val s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : T → Thread → Prop, (∀ t, g t → Set.Finite {s | F t s}) ∧
      (∀ t s, g t → F t s → Voted v f H t s) ∧
      Choice.Run P g 1 R W x N F := by
  obtain ⟨G,fin,sub,pre⟩ := Choice.FiniteLane.collect (H := H) (x := x)
    cover rd wr inputs outputs free go
    (fun t s ht h => ((ready t s ht h).exchange (code t ht) rfl).site)
  refine ⟨Voted v f G,fun t ht => Voted.finite (fin t ht),?_,?_⟩
  · rintro t _ ht ⟨s,h,rfl⟩
    exact ⟨s,sub _ _ ht h,rfl⟩
  · exact voted pre fin cover code
      (fun t s ht h => ready t s ht (sub _ _ ht h)) start

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ballot
