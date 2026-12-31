import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBallot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryLayout

/-!
# The two ballots of white_kernel

Instruction 156 collects the tie predicate of register 145 under the mask of
register 146 into register 147. Instruction 2220 collects the acceptance
predicate of register 2020 under the mask of register 2021 into register 2022.

A block of the launch has 64 threads, so it holds two physical warps. The warp
with global number `k` consists of the lanes `t` with `Entry.warp t = k`, and
lane `t` contributes bit `Entry.lane t` of the ballot word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Ballot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (machine Id)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The instructions -/

/-- The ballot of the tied lanes. -/
def tie : Site := ⟨156,145,146,147⟩

/-- The ballot of the accepting lanes. -/
def accept : Site := ⟨2220,2020,2021,2022⟩

/-- Both ballots are at the same positions for every shift except 11. -/
theorem tie_code {p : Entry.Params} (plain : p.shift ≠ 11) :
    tie.Code (kernel p.base p.width).body := by
  rw [show (kernel p.base p.width).body = listing p.shift p.width from body_eq _ plain]
  rfl

theorem accept_code {p : Entry.Params} (plain : p.shift ≠ 11) :
    accept.Code (kernel p.base p.width).body := by
  rw [show (kernel p.base p.width).body = listing p.shift p.width from body_eq _ plain]
  rfl

/-! ## Warps of a block of 64 threads -/

variable {p : Entry.Params} {k l : ℕ} {f : ℕ → Bool} {s : Thread} {v : Site}
  {x : State (Id p)} {R W : Loc → Prop} {M N : Mem} {H : Id p → Thread → Prop}

/-- The lanes of the physical warp with global number `k`. -/
def warpOf (k : ℕ) (t : Id p) : Prop := Entry.warp t = k

theorem lane_val (t : Id p) : ((machine p).env t).lane.val = Entry.lane t :=
  (Entry.lane_eq t).symm

private theorem tid_lt (t : Id p) : t.2.val < 64 := t.2.isLt

/-- Two lanes meet at a full-warp rendezvous exactly when they have the same
global warp number. -/
theorem part_iff (t u : Id p) : part (machine p) .warp t u ↔ Entry.warp u = Entry.warp t := by
  have ht := tid_lt t
  have hu := tid_lt u
  change (u.1.val = t.1.val ∧ (Block.Scope.warp = Block.Scope.cta ∨ u.2.val/32 = t.2.val/32)) ↔
    (u.1.val*64+u.2.val)/32 = (t.1.val*64+t.2.val)/32
  simp only [reduceCtorEq,false_or]
  omega

theorem exchange_iff (t u : Id p) :
    part (machine p) (.exchange .warp) t u ↔ Entry.warp u = Entry.warp t := by
  rw [← part_iff]
  simp only [part,Scope.width,reduceCtorEq,false_or]

/-- A warp below the end of the grid is a complete exchange group. -/
theorem cover (hk : k < 2*p.blocks) : Cover (machine p) (warpOf (p := p) k) .warp := by
  refine ⟨?_,?_,?_⟩
  · have hb : k/2 < p.blocks*1*1 := by omega
    have ht : k%2*32 < 64*1*1 := by omega
    refine ⟨((⟨k/2,hb⟩,⟨k%2*32,ht⟩) : Id p),?_⟩
    change (k/2*64+k%2*32)/32 = k
    omega
  · intro t ht u
    have hw : Entry.warp (p := p) t = k := ht
    exact (exchange_iff (p := p) t u).trans (by rw [hw]; rfl)
  · intro t ht j _
    have lt := tid_lt (p := p) t
    have hw : Entry.warp (p := p) t = k := ht
    have hi : 32*(t.2.val/32)+j.val < 64*1*1 := by omega
    refine ⟨((t.1,⟨32*(t.2.val/32)+j.val,hi⟩) : Id p),?_,?_⟩
    · rw [← hw]
      change (t.1.val*64+(32*(t.2.val/32)+j.val))/32 = (t.1.val*64+t.2.val)/32
      omega
    · apply Fin.ext
      change (32*(t.2.val/32)+j.val)%32 = j.val
      omega

/-! ## Any ballot of the kernel -/

/-- The exchange of one lane, from its raw registers. -/
theorem lane (code : v.Code (kernel p.base p.width).body) (t : Id p)
    (h : v.Ready f (Entry.lane t) s) :
    Exchange .warp ((machine p).env t) s (offers v.pc f) (v.cast f s) :=
  h.exchange code (lane_val t)

/-- All lanes of a warp take the ballot in one step. Lane `t` votes
`f (Entry.lane t)` and every lane receives the word `mask f`. -/
theorem warp (code : v.Code (kernel p.base p.width).body) (hk : k < 2*p.blocks)
    (ready : ∀ t, Entry.warp t = k → v.Ready f (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (warpOf k) 1 blank blank x (after v f x) :=
  spec (cover hk) (fun _ _ => code) fun t ht => lane_val t ▸ ready t ht

/-- Join the divergent paths of the 32 lanes and issue their common
ballot. Retain a finite set of local states for the continuation. -/
theorem collect (code : v.Code (kernel p.base p.width).body) (hk : k < 2*p.blocks)
    (rd wr : Id p → Loc → Prop)
    (inputs : ∀ t, Entry.warp t = k → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, Entry.warp t = k ∧ wr t l)
    (free : ∀ t u, Entry.warp t = k → Entry.warp u = k →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, Entry.warp t = k →
      Choice.FiniteLane (machine p) t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (ready : ∀ t s, Entry.warp t = k → H t s → v.Ready f (Entry.lane t) s)
    (start : ∀ l, R l → ¬W l → x.mem l = N l) :
    ∃ F : Id p → Thread → Prop, (∀ t, Entry.warp t = k → Set.Finite {s | F t s}) ∧
      (∀ t s, Entry.warp t = k → F t s → Voted v f H t s) ∧
      Choice.Run (machine p) (warpOf k) 1 R W x N F := by
  obtain ⟨G,fin,sub,pre⟩ := Choice.FiniteLane.collect (H := H) (x := x)
    (cover hk) rd wr inputs outputs free go
    (fun t s ht h => (lane code t (ready t s ht h)).site)
  refine ⟨Voted v f G,fun t ht => Voted.finite (fin t ht),?_,?_⟩
  · rintro t _ ht ⟨s,h,rfl⟩
    exact ⟨s,sub _ _ ht h,rfl⟩
  · exact voted pre fin (cover hk) (fun _ _ => code)
      (fun t s ht h => lane_val t ▸ ready t s ht (sub _ _ ht h)) start

/-! ## The tie ballot at instruction 156 -/

theorem tie_ready (safe : s.fault = false) (line : s.pc = 156)
    (flag : s.regs 145 = some (f l).toNat) (full : s.regs 146 = some 4294967295) :
    tie.Ready f l s :=
  ⟨safe,line,flag,full⟩

/-- The lane after the tie ballot. Register 147 holds the word of the tied lanes. -/
theorem tie_cast (h : tie.Ready f l s) :
    (tie.cast f s).fault = false ∧ (tie.cast f s).pc = 157 ∧
      (tie.cast f s).regs 147 = some (mask f) ∧
      ∀ r, r ≠ 147 → (tie.cast f s).regs r = s.regs r :=
  h.cast

theorem tie_lane (plain : p.shift ≠ 11) (t : Id p) (h : tie.Ready f (Entry.lane t) s) :
    Exchange .warp ((machine p).env t) s (offers 156 f) (tie.cast f s) :=
  lane (tie_code plain) t h

theorem tie_warp (plain : p.shift ≠ 11) (hk : k < 2*p.blocks)
    (ready : ∀ t, Entry.warp t = k → tie.Ready f (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (warpOf k) 1 blank blank x (after tie f x) :=
  warp (tie_code plain) hk ready

/-! ## The acceptance ballot at instruction 2220 -/

theorem accept_ready (safe : s.fault = false) (line : s.pc = 2220)
    (flag : s.regs 2020 = some (f l).toNat) (full : s.regs 2021 = some 4294967295) :
    accept.Ready f l s :=
  ⟨safe,line,flag,full⟩

/-- The lane after the acceptance ballot. Register 2022 holds the word of the
accepting lanes. -/
theorem accept_cast (h : accept.Ready f l s) :
    (accept.cast f s).fault = false ∧ (accept.cast f s).pc = 2221 ∧
      (accept.cast f s).regs 2022 = some (mask f) ∧
      ∀ r, r ≠ 2022 → (accept.cast f s).regs r = s.regs r :=
  h.cast

theorem accept_lane (plain : p.shift ≠ 11) (t : Id p)
    (h : accept.Ready f (Entry.lane t) s) :
    Exchange .warp ((machine p).env t) s (offers 2220 f) (accept.cast f s) :=
  lane (accept_code plain) t h

theorem accept_warp (plain : p.shift ≠ 11) (hk : k < 2*p.blocks)
    (ready : ∀ t, Entry.warp t = k → accept.Ready f (Entry.lane t) (x.thread t)) :
    Block.Spec (machine p) (warpOf k) 1 blank blank x (after accept f x) :=
  warp (accept_code plain) hk ready

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Ballot
