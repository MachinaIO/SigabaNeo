import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinner

/-! # Shuffling a signed candidate as two words followed by its decision code -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 8200000


namespace Draw
variable {p : Plan} {a : Draw p} {pos i k j x y : ℕ} {M N : Mem}
  {R W : WriteSet} {s z : Thread} {T : Type} {P : Machine T} {t : T}


def sendHigh : Shuffle.Site := ⟨831,711,705,712,262,713,714⟩
def sendLow : Shuffle.Site := ⟨832,710,705,712,262,715,716⟩
def sendFlag : Shuffle.Site := ⟨836,614,705,712,262,720,721⟩
def sendAccept : Shuffle.Site := ⟨3232,2888,705,712,262,2889,2890⟩

theorem high_code : sendHigh.Code gadget_kernel.body := rfl
theorem low_code : sendLow.Code gadget_kernel.body := rfl
theorem flag_code : sendFlag.Code gadget_kernel.body := rfl
theorem accept_code : sendAccept.Code gadget_kernel.body := rfl

def upperWord (a : Draw p) (pos i : ℕ) := point 832
  ((713,a.high pos (a.winner pos))::(710,a.low pos i)::a.selected pos i)

def bothWords (a : Draw p) (pos i : ℕ) := point 833
  ((715,a.low pos (a.winner pos))::(713,a.high pos (a.winner pos))::a.selected pos i)

def yes (a : Draw p) (pos i : ℕ) := decide (a.quick pos i = some true)
def relay (a : Draw p) (pos i : ℕ) :=
  (717,a.value pos)::(719,(a.yes pos i).toNat)::a.selected pos i
def send (a : Draw p) (pos i : ℕ) := point 836 (a.relay pos i)
def received (a : Draw p) (pos i : ℕ) :=
  point 837 ((720,a.flag pos (a.winner pos))::a.relay pos i)

theorem member_eq (k : ℕ) : Shuffle.member (octet k).val = mask k := by
  rw [Shuffle.member_eq,Winner.mask_eq];rfl

theorem castKept {v : Shuffle.Site} (f : ℕ → ℕ) (w : ℕ) (s : Thread) (lt : v.dst < v.flag) :
    Kept v.dst s (v.cast f w s) :=
  fun r hr _ hx => (Shuffle.Site.cast_keep _ _ _ hr.ne (hr.trans lt).ne).trans hx

theorem upperReady (h : Live s (a.nominate pos i)) :
    sendHigh.Ready (a.high pos) (a.winner pos) (octet a.state.row).val i s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl,h.reg _ _ rfl,by rw [member_eq];exact h.reg _ _ rfl⟩

theorem upperCast (h : Live s (a.nominate pos i)) :
    Live (sendHigh.cast (a.high pos) (a.winner pos) s) (a.upperWord pos i) := by
  have keep := castKept (a.high pos) (a.winner pos) s (by decide : sendHigh.dst < sendHigh.flag)
  have ok := upperReady h
  have fit : a.high pos (a.winner pos) < 2^32 := Nat.mod_lt _ (by decide)
  have data := ok.cast_word (by decide) fit
  obtain ⟨safe,pc,_⟩ := ok.cast (by decide)
  exact (Live.refl safe).cut pc ⟨data,h.save keep rfl (kept% 66)⟩

theorem lowerReady (h : Live s (a.upperWord pos i)) :
    sendLow.Ready (a.low pos) (a.winner pos) (octet a.state.row).val i s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl,h.reg _ _ rfl,by rw [member_eq];exact h.reg _ _ rfl⟩

theorem lowerCast (h : Live s (a.upperWord pos i)) :
    Live (sendLow.cast (a.low pos) (a.winner pos) s) (a.bothWords pos i) := by
  have keep := castKept (a.low pos) (a.winner pos) s (by decide : sendLow.dst < sendLow.flag)
  have ok := lowerReady h
  have fit : a.low pos (a.winner pos) < 2^32 := Nat.mod_lt _ (by decide)
  have data := ok.cast_word (by decide) fit
  obtain ⟨safe,pc,_⟩ := ok.cast (by decide)
  exact (Live.refl safe).cut pc ⟨data,h.save keep rfl (kept% 66)⟩

private theorem join (hx : x < 2^64) : AluOp.apply (.pack 32)
    [bits x 0 32,bits x 32 32] = x := by
  change cat 32 (bits x 32 32) (bits x 0 32) = x
  unfold cat bits
  omega

private theorem yes_eq (o : Option Bool) :
    choose 1 0 (bit (Cmp.eq.on 32 true (Screen.code o) 1)) = (decide (o = some true)).toNat := by
  cases o with
  | none => rfl
  | some v => cases v <;> rfl

theorem packValue (u : Screen.At .gadget P t) (a : Draw p) (pos i : ℕ) :
    Through P t blank blank M (a.bothWords pos i) M (a.send pos i) := by
  have val := join (a.value_lt pos (a.winner pos))
  refine through (path:=.block 3 [] .stop) u ?_
  exact path%[3,rfl,rfl,congrArg some val,congrArg some (yes_eq (a.quick pos i)),kept% 65]

theorem flagReady (h : Live s (a.send pos i)) :
    sendFlag.Ready (a.flag pos) (a.winner pos) (octet a.state.row).val i s :=
  ⟨h.safe,h.pc,h.reg _ _ rfl,h.reg _ _ rfl,h.reg _ _ rfl,by rw [member_eq];exact h.reg _ _ rfl⟩

theorem code_lt (o : Option Bool) : Screen.code o < 2^32 := by
  cases o with
  | none => decide
  | some v => cases v <;> decide

theorem flagCast (h : Live s (a.send pos i)) :
    Live (sendFlag.cast (a.flag pos) (a.winner pos) s) (a.received pos i) := by
  have keep := castKept (a.flag pos) (a.winner pos) s (by decide : sendFlag.dst < sendFlag.flag)
  have ok := flagReady h
  have fit : a.flag pos (a.winner pos) < 2^32 := code_lt _
  have data := ok.cast_word (by decide) fit
  obtain ⟨safe,pc,_⟩ := ok.cast (by decide)
  exact (Live.refl safe).cut pc ⟨data,h.save keep rfl (kept% 67)⟩
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
