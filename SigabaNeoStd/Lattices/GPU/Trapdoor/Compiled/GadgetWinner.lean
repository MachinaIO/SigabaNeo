import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOffer

/-! # Selecting the first lane and reserving its prefix on the shared tape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 7500000

namespace Draw
variable {p : Plan} {a : Draw p} {pos i k j x y : ℕ} {M N : Mem}
  {R W : WriteSet} {s z : Thread} {T : Type} {P : Machine T} {t : T}

def tally (a : Draw p) (pos : ℕ) := Ballot.word (a.vote pos) (position a.state.row)
def voted (a : Draw p) (pos i : ℕ) :=
  point 818 ((699,a.tally pos)::a.flags pos i)
def low (a : Draw p) (pos i : ℕ) := bits (a.offer pos i).value 0 32
def high (a : Draw p) (pos i : ℕ) := bits (a.offer pos i).value 32 32
def value (a : Draw p) (pos : ℕ) := (a.offer pos (a.winner pos)).value

def selected (a : Draw p) (pos i : ℕ) :=
  [(705,a.winner pos),(709,a.used pos),(712,6175)] ++ a.flags pos i

def nominate (a : Draw p) (pos i : ℕ) :=
  point 831 ((711,a.high pos i)::(710,a.low pos i)::a.selected pos i)

def retry (a : Draw p) (k i : ℕ) := point 3242 (a.loopRegs k i)

theorem vote_result (h : Live s (a.voting pos i)) :
    Live (ballotSite.cast (a.vote pos) (octet a.state.row) s) (a.voted pos i) := by
  have kept : Kept 699 s (ballotSite.cast (a.vote pos) (octet a.state.row) s) :=
    fun r hr _ hx => (Ballot.Site.cast_keep (v:=ballotSite) _ _ _
      (show r ≠ 699 by omega)).trans hx
  obtain ⟨ok,pc,dst,_⟩ := (ready h).cast
  exact (Live.refl ok).cut pc ⟨dst,h.save kept rfl (kept% 62)⟩

def groupWord (v k : ℕ) := AluOp.apply (.and 32) [v,mask k]
def locate (v k : ℕ) :=
  AluOp.apply (.sub 32) [Lanes.index (groupWord v k),position k]
def consumed (w step : ℕ) :=
  extend ((((w+1)%2^32)*narrow step)%2^32)

theorem group_eq (a : Draw p) (pos : ℕ) :
    groupWord (a.tally pos) a.state.row = a.tally pos := by
  change (a.tally pos &&& mask a.state.row)%2^32 = _
  rw [mask,← Winner.mask_eq]
  exact (congrArg (· % 2^32) (Ballot.masked_word (a.vote pos) (position a.state.row))).trans
    (Nat.mod_eq_of_lt (Ballot.word_lt _ (position_le _)))

theorem empty_test (a : Draw p) (pos : ℕ) :
    taken (bit (Cmp.eq.on 32 true (groupWord (a.tally pos) a.state.row) 0)) =
      decide (a.winner pos = 8) := by
  rw [group_eq,taken_bit]
  apply Bool.eq_iff_iff.mpr
  have fit : a.tally pos < 2^32 := Ballot.word_lt _ (position_le _)
  rw [decide_eq_true_iff,signed32 fit (by decide : 0 < 2^32)]
  have z := Winner.masked_eq_zero (V:=a.tally pos) (g:=position a.state.row)
  rw [show Winner.masked (a.tally pos) (position a.state.row) = a.tally pos from
    Ballot.masked_word _ _] at z
  exact z.trans (Iff.of_eq (congrArg (· = 8) (Ballot.winner_word _ _)))

theorem locate_eq (win : a.winner pos < 8) :
    locate (a.tally pos) a.state.row = a.winner pos := by
  have bound := position_le a.state.row
  have w : Winner.winner (a.tally pos) (position a.state.row) = a.winner pos :=
    Ballot.winner_word _ _
  have hit := Winner.index_masked bound (w.trans_lt win)
  rw [show Winner.masked (a.tally pos) (position a.state.row) = a.tally pos from
    Ballot.masked_word _ _,w] at hit
  rw [locate,group_eq,hit,wrap_sub _ _ (by omega)]
  omega

theorem Valid.used_eq (h : a.Valid) (start : pos ≤ p.limit) (win : a.winner pos < 8) :
    (pos + consumed (locate (a.tally pos) a.state.row) a.pace)%2^64 = a.used pos := by
  have e : consumed (a.winner pos) a.pace = a.pace*(a.winner pos+1) := by
    unfold consumed
    rw [narrow_eq (by rcases h.pace_eq with e|e <;> omega),Nat.mod_eq_of_lt
      (show a.winner pos+1 < 2^32 by omega),Nat.mul_comm]
    have lo : a.pace*(a.winner pos+1) < 2^32 := by
      rcases h.pace_eq with e|e <;> rw [e] <;> omega
    rw [Nat.mod_eq_of_lt lo,extend_eq lo]
  have lt := (h.used_range start win).2.trans (by decide : 2^37 < 2^64)
  rw [locate_eq win,e]
  exact Nat.mod_eq_of_lt lt

theorem Valid.select (h : a.Valid) (u : Screen.At .gadget P t) (start : pos ≤ p.limit)
    (win : a.winner pos < 8) (i : ℕ) :
    Through P t blank blank M (a.voted pos i) M (a.nominate pos i) := by
  have test := (empty_test a pos).trans (decide_eq_false win.ne)
  refine through (path:=.block 2 [] (.branch false (.block 10 [] .stop))) u ?_
  exact path%[2,congrArg some test,9,rfl,rfl,rfl,rfl,congrArg some (locate_eq win),
    congrArg some (h.used_eq start win),kept% 63]

theorem Valid.empty (h : a.Valid) (u : Screen.At .gadget P t) (start : pos ≤ p.limit)
    (no : a.winner pos = 8) (i : ℕ) :
    Through P t blank blank M (a.voted pos i) M (a.retry (pos+8*a.pace) i) := by
  have test := (empty_test a pos).trans (decide_eq_true no)
  have step : (pos + extend ((narrow a.pace <<< 3)%2^32))%2^64 = pos+8*a.pace := by
    have := h.state.plan.budget
    rcases h.pace_eq with e|e <;> rw [e] <;>
      first | exact (Nat.mod_eq_of_lt (show pos+8 < 2^64 by omega)).trans (by omega)
            | exact (Nat.mod_eq_of_lt (show pos+16 < 2^64 by omega)).trans (by omega)
  refine through (path:=.block 2 [] (.branch true (.block 4 [] .stop))) u ?_
  exact path%[2,congrArg some test,4,rfl,rfl,congrArg some step,kept% 54]
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
