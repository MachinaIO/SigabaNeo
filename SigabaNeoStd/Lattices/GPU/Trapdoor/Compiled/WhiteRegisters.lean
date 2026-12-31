import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteRound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteDecision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOverflowSite

/-!
# Loop registers at the first ballot of white
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Sum.DecisionFirst.FP (code)
open Entry (Params Id machine lane)

variable {p : Params} {a : Round p} {t : Id p} {s z : Thread} {M N : Mem} {R : WriteSet}

/-- Registers below 24 remain fixed for a lane across every round. -/
def fixed (t : Id p) : SymRegs :=
  (19,u (2^lane t-1))::(21,u (Entry.warp t*White.row p.shift+lane t))::
  (22,u (Entry.warp t*White.row p.shift+reserve p.shift))::(23,0)::Entry.frame t

def regs (a : Round p) (t : Id p) : SymRegs :=
  (24,u a.index)::(25,u a.used)::(26,u a.made)::fixed t

def Holds (a : Round p) (t : Id p) (s : Thread) :=
  ∀ r v, look (a.regs t) r = some v → s.regs r = some v.toNat

theorem fixed_lt {r : ℕ} {v : UInt64} (h : look (fixed t) r = some v) : r < 24 := by
  have m := Roots.look_mem h
  simp only [fixed,Entry.frame,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  omega

theorem regs_lt (a : Round p) (t : Id p) {x} (h : x ∈ a.regs t) : x.1 < 27 := by
  simp only [regs,fixed,Entry.frame,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem Holds.kept (h : a.Holds t s) (keep : ∀ i < 27, z.regs i = s.regs i) : a.Holds t z :=
  fun i v e => (keep i (a.regs_lt t (Roots.look_mem e))).trans (h i v e)

theorem Holds.arrive (h : a.Holds t s) (safe : s.fault = false) (line : s.pc = 2239) :
    Abs s 2239 (Overflow.arrived t a.made) :=
  ⟨safe,line,fun i v e => h _ _ (Live.sub (ρ := a.regs t)
    (ρ' := Overflow.arrived t a.made) ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ i v e)⟩

theorem initial (f : Tape) (k : ℕ) (hs : Abs s 25 (Entry.entered t)) :
    Abs s 25 (regs (⟨f,k,0,0,0⟩ : Round p) t) :=
  hs.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

/-- Local data at instruction 156. Only the registers live through the
ballot are specified. -/
structure Offered (a : Round p) (t : Id p) (s : Thread) : Prop where
  hold : a.Holds t s
  input : Decision.Input p.shift s (a.second (lane t)) (a.word (lane t))
  codeReg : s.regs 61 = some (code (a.verdict (lane t)))
  ready : Ballot.tie.Ready a.ties (lane t) s

/-- Every round of a valid warp lies in front of the tie triples. -/
theorem room (valid : a.Valid) (t : Id p) :
    a.index*pace p.shift+lane t < reserve p.shift := by
  have range := valid.iter
  have hl := Entry.lane_lt t
  rcases shape_cases p.shift with ⟨-,e₁,e₂,-⟩ | ⟨-,e₁,e₂,-⟩ <;> rw [e₁,e₂] <;> omega

theorem offer (hb : 2 ≤ p.base) (src : Entry.Input p (fun i => (a.tape i).val))
    (valid : a.Valid) (ht : Entry.warp t = a.row)
    (hr : ∀ l, p.coins.field 8 (Entry.word t a.index) l → R l)
    (hr₂ : p.shift ≠ 0 → ∀ l, p.coins.field 8 (Entry.second t a.index) l → R l)
    (hs : Abs s 25 (a.regs t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ a.Offered t z := by
  have plain := src.bounded.plain
  have fits := room valid t
  have act := valid.active_lane ht
  obtain ⟨y,pre,hy⟩ := Entry.fetch (N := N) src act
    (k := a.index) fits hr hs ⟨rfl,rfl,rfl,trivial⟩
  have addr := hy.2.2 31 _ rfl
  rw [Entry.word_eq] at addr
  rw [← a.word_eq ht] at hy
  have reg : y.regs 32 = some (a.word (lane t)).val :=
    (hy.2.2 32 (u (a.word (lane t)).val) rfl).trans (congrArg some
      (toNat_ofNat_lt (a.word (lane t)).isLt))
  have hold : a.Holds t y := by
    intro i v e
    exact hy.2.2 i v ((Entry.fetched_keep (.inl (a.regs_lt t (Roots.look_mem e)))).trans e)
  have ld : p.shift ≠ 0 → Load ((machine p).env t) R (machine p).init (.sp .global)
      (Candidate.loadWidth p.shift)
      (Lachesis.ofInt 64 (((addPtr p.coins.addr (8*Entry.word t a.index)).toNat : ℤ)+256))
      (Candidate.loaded p.shift (a.second (lane t)).val) := by
    intro two
    rw [a.second_eq hb two ht]
    exact Entry.readSecond src act fits two (hr₂ two)
  obtain ⟨z,path,hz⟩ := Offer.offer (R := R) (M := (machine p).init) (N := N)
    (e := (a.second (lane t)).val) (Candidate.listing_code p.width plain)
    (Filter.listing_code p.shift p.width) p.shift_le plain (Entry.listed plain t)
    (Entry.window t) hy.1 hy.2.1 reg (a.word (lane t)).isLt (hold 23 0 rfl)
    (fun _ => addr) ld
    (fun _ hm => .inl ((a.regs_lt t hm).trans (by decide))) hold
  obtain ⟨safe,line,b,val,pref,d,c,flag,full,kept⟩ := Offer.offered_registers p.shift_le
    (a.word (lane t)).isLt (fun _ hm => .inl ((a.regs_lt t hm).trans (by decide))) hz
  refine ⟨z,pre.before path,kept,⟨b,val,pref,d⟩,c,Ballot.tie_ready safe line ?_ full⟩
  rw [a.tied,flag]
  unfold Round.verdict
  cases Offer.verdict p.shift (a.second (lane t)).val (a.word (lane t)).val <;> rfl

theorem Offered.start (h : a.Offered t s) (src : Entry.Input p (fun i => (a.tape i).val))
    (v : a.Valid) (ht : Entry.warp t = a.row) :
    Tie.Start Tie.white (Ballot.tie.cast a.ties s) (Ballot.mask a.ties) (2^lane t-1)
      a.used (code (a.verdict (lane t))) (a.row*White.row p.shift+reserve p.shift)
      p.coins.addr := by
  obtain ⟨safe,line,mask,keep⟩ := Ballot.tie_cast h.ready
  have hl := Entry.lane_lt t
  have hp : 2^lane t ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hu := v.room
  have hw : (a.row+1)*White.row p.shift ≤ p.warps*White.row p.shift :=
    Nat.mul_le_mul_right _ v.active
  have len : White.row p.shift = reserve p.shift+72 := rfl
  have top := src.source.top src.admit
  unfold Entry.tapeWords at top
  rw [Nat.succ_mul] at hw
  refine ⟨safe,line,mask,?_,?_,(keep _ (by decide)).trans h.codeReg,?_,?_,
    Ballot.mask_lt _,hu,Filter.code_lt _,?_⟩
  · exact (keep _ (by decide)).trans ((h.hold 19 (u (2^lane t-1)) rfl).trans
      (congrArg some (toNat_ofNat_lt (by omega))))
  · exact (keep _ (by decide)).trans ((h.hold 25 (u a.used) rfl).trans
      (congrArg some (toNat_ofNat_lt (by omega))))
  · have e := h.hold 22 (u (Entry.warp t*White.row p.shift+reserve p.shift)) rfl
    rw [ht] at e
    exact (keep _ (by decide)).trans (e.trans (congrArg some (toNat_ofNat_lt (by omega))))
  · exact (keep _ (by decide)).trans ((h.hold 6 (u p.coins.addr) rfl).trans
      (congrArg some (toNat_ofNat_lt src.bounded.coins)))
  · intro fit tied
    rw [a.ties_total] at fit
    have lt := (a.need _ hl ((Decision.code_tie _).mp tied)).trans_le fit
    rw [a.triple hl.le]
    clear * - top hw lt len
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
