import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRelay

/-! # The selected lane alone resolves ties and votes on acceptance -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 9100000


namespace Draw
variable {p : Plan} {a : Draw p} {pos i k j x y : ℕ} {M N : Mem}
  {R W : WriteSet} {s z : Thread} {T : Type} {P : Machine T} {t : T}


def reported (a : Draw p) (pos i : ℕ) :=
  if a.winner pos = i then a.accept pos i else a.yes pos i

def carry (a : Draw p) (pos i : ℕ) : Bindings :=
  [(705,a.winner pos),(712,6175),(717,a.value pos)] ++ a.saved i

def announcement (a : Draw p) (pos i : ℕ) :=
  [(272,a.advance pos)] ++ a.carry pos i

def confirm (a : Draw p) (pos i : ℕ) :=
  point 3231 ((719,(a.reported pos i).toNat)::a.announcement pos i)

def sendResult (a : Draw p) (pos i : ℕ) :=
  point 3232 ((2888,(a.reported pos i).toNat)::a.announcement pos i)

def receivedResult (a : Draw p) (pos i : ℕ) :=
  point 3233 ((2889,(a.accept pos (a.winner pos)).toNat)::a.announcement pos i)

def resolving (a : Draw p) (pos i : ℕ) :=
  point 849 ([(723,a.advance pos),(709,a.used pos)] ++ a.distanceWords pos i ++
    [(520,(a.offer pos i).value),(519,(a.offer pos i).b),(518,(a.offer pos i).top.val)] ++
    a.carry pos i)

private theorem plain_yes (o : Option Bool) (h : o.isNone = false) (fallback : Bool) :
    o.getD fallback = decide (o = some true) := by
  cases o with
  | none => contradiction
  | some b => cases b <;> rfl

theorem no_tie (e : a.tied pos = false) (i : ℕ) :
    a.reported pos i = a.yes pos i := by
  unfold reported
  split
  next eq =>
    subst i
    exact plain_yes _ e _
  · rfl

private theorem notTie (o : Option Bool) :
    taken (bit (Cmp.ne.on 32 true (Screen.code o) 2)) = (!o.isNone) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem pass (u : Screen.At .gadget P t) (e : a.tied pos = false) (i : ℕ) :
    Through P t blank blank M (a.received pos i) M (a.confirm pos i) := by
  have br := notTie (a.quick pos (a.winner pos))
  rw [tied] at e
  rw [e] at br
  have rep := (no_tie (a:=a) (pos:=pos) e i).symm
  have adv : a.advance pos = a.used pos := by simp [advance,tied,e]
  unfold confirm announcement
  rw [adv,← rep]
  refine through (path:=.block 2 [] (.branch true .stop)) u ?_
  exact path%[2,congrArg some br,rfl,rfl,kept% 59]

theorem Valid.need (h : a.Valid) (start : pos ≤ p.limit) (win : a.winner pos < 8)
    (tie : a.tied pos = true) :
    taken (bit (Cmp.ne.on 32 true (a.flag pos (a.winner pos)) 2)) = false ∧
    (a.used pos+3)%2^64 = a.advance pos ∧
    taken (bit (Cmp.gt.on 64 false ((a.used pos+3)%2^64) p.limit)) =
      decide (p.limit < a.used pos+3) := by
  have lt : a.used pos+3 < 2^64 := by have := h.used_range start win;omega
  have lim := h.state.plan.budget.trans (by decide : 2^36 < 2^64)
  refine ⟨(notTie _).trans (congrArg not tie),?_,?_⟩
  · rw [advance,tie,ite_eq_left rfl,Nat.mod_eq_of_lt lt]
  · rw [taken_bit]
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt lim,Int.ofNat_lt]

theorem Valid.late (h : a.Valid) (u : Screen.At .gadget P t) (start : pos ≤ p.limit)
    (win : a.winner pos < 8) (tie : a.tied pos = true) (short : p.limit < a.used pos+3)
    (i : ℕ) :
    Through P t blank blank M (a.received pos i) M (a.state.sampled i none) := by
  obtain ⟨b,_,c⟩ := h.need start win tie
  rw [decide_eq_true short] at c
  refine through (path:=.block 2 [] (.branch false (.block 5 [] (.branch true .stop)))) u ?_
  exact path%[2,congrArg some b,5,congrArg some c,rfl,rfl,kept% 44]

theorem Valid.tieGuard (h : a.Valid) (u : Screen.At .gadget P t) (start : pos ≤ p.limit)
    (win : a.winner pos < 8) (tie : a.tied pos = true) (fit : a.used pos+3 ≤ p.limit)
    (hi : i < 8) :
    Through P t blank blank M (a.received pos i) M
      (if a.winner pos = i then a.resolving pos i else a.confirm pos i) := by
  obtain ⟨b,adv,c⟩ := h.need start win tie
  rw [decide_eq_false (not_lt.mpr fit)] at c
  have eq : taken (bit (Cmp.ne.on 32 true (a.winner pos) i)) = decide (a.winner pos ≠ i) := by
    rw [taken_bit,decide_not]
    exact congrArg not (Bool.eq_iff_iff.mpr ((signed32 (win.trans (by decide))
      (hi.trans (by decide))).trans decide_eq_true_iff.symm))
  split
  next who =>
    rw [decide_eq_false (not_not.mpr who)] at eq
    refine through (path:=.block 2 [] (.branch false (.block 5 [] (.branch false
      (.block 2 [] (.branch false .stop)))))) u ?_
    exact path%[2,congrArg some b,5,congrArg some c,2,congrArg some eq,rfl,rfl,
      congrArg some adv,kept% 64]
  next who =>
    rw [decide_eq_true who] at eq
    unfold confirm reported
    rw [ite_eq_right who]
    refine through (path:=.block 2 [] (.branch false (.block 5 [] (.branch false
      (.block 2 [] (.branch true .stop)))))) u ?_
    exact path%[2,congrArg some b,5,congrArg some c,2,congrArg some eq,rfl,rfl,
      rfl,congrArg some adv,kept% 57]

theorem announce (u : Screen.At .gadget P t) (a : Draw p) (pos i : ℕ) :
    Through P t blank blank M (a.confirm pos i) M (a.sendResult pos i) := by
  unfold confirm sendResult
  cases a.reported pos i <;>
    refine through (path:=.block 1 [] .stop) u ?_ <;> exact path%[1,rfl,rfl,kept% 59]

theorem acceptReady (h : Live s (a.sendResult pos i)) :
    sendAccept.Ready (fun j => (a.reported pos j).toNat) (a.winner pos)
      (octet a.state.row).val i s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl,h.reg _ _ rfl,by rw [member_eq];exact h.reg _ _ rfl⟩

theorem acceptCast (h : Live s (a.sendResult pos i)) :
    Live (sendAccept.cast (fun j => (a.reported pos j).toNat) (a.winner pos) s)
      (a.receivedResult pos i) := by
  have keep := castKept (fun j => (a.reported pos j).toNat) (a.winner pos) s
    (by decide : sendAccept.dst < sendAccept.flag)
  have ok := acceptReady h
  have data := ok.cast_word (by decide) (by
    dsimp
    cases a.reported pos (a.winner pos) <;> decide)
  simp only [reported,ite_true] at data
  obtain ⟨safe,pc,_⟩ := ok.cast (by decide)
  exact (Live.refl safe).cut pc ⟨data,h.save keep rfl (kept% 58)⟩

theorem finish (u : Screen.At .gadget P t) (a : Draw p) (pos i : ℕ) :
    Through P t blank blank M (a.receivedResult pos i) M
      (if a.accept pos (a.winner pos) then a.state.sampled i (some (a.accepted pos))
        else a.retry (a.advance pos) i) := by
  unfold receivedResult
  split
  next e =>
    rw [e]
    refine through (path:=.block 3 [] (.branch false (.branch true .stop))) u ?_
    exact path%[3,rfl,rfl,rfl,rfl,kept% 45]
  next e =>
    rw [Bool.eq_false_iff.mpr e]
    refine through (path:=.block 3 [] (.branch true .stop)) u ?_
    exact path%[3,rfl,rfl,rfl,kept% 55]
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
