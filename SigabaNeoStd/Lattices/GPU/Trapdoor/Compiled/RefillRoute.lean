import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillQuick

/-!
# Routing a refill through the binary64 filter
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Arrays (coinAddr lowAddr highAddr)
variable {Y L U : ℕ} {v : ℕ → UInt64}

/-- Values still live if a tie requires the next refill. -/
def checkpoint (X Y i : ℕ) : UInt64 :=
  if 11 ≤ i then u (Fixed.word Y (i-11))
  else if 2 ≤ i ∧ i < 10 then u (Fixed.word (operand X) (i-2))
  else u (Fixed.word X i)

theorem complete_words (X Y : ℕ) : Save.Total (checkpoint X Y) X Y := by
  constructor
  · intro i hi
    rw [checkpoint,ite_eq_right (by omega)]
    split
    · rw [word_small,operand_word X (by omega),Nat.sub_add_cancel (by omega)]
    · exact word_small _ _
  · intro i _
    rw [checkpoint,ite_eq_left (by omega),show 11+i-11 = i by omega,word_small]

def addresses (v : ℕ → UInt64) : SymRegs :=
  (6,u coinAddr)::(7,u lowAddr)::(8,u highAddr)::Save.held v

def lowerInputs (L : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (801,u (Fixed.word L 0))::(800,u (Fixed.word L 1))::(799,u (Fixed.word L 2))::
  (798,u (Fixed.word L 3))::(797,u (Fixed.word L 4))::(796,u (Fixed.word L 5))::
  (802,u (Fixed.word L 6))::(795,u (Fixed.word L 7))::addresses v

def upperInputs (L U : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (743,u (Fixed.word U 0))::(749,u (Fixed.word U 1))::(755,u (Fixed.word U 2))::
  (761,u (Fixed.word U 3))::(767,u (Fixed.word U 4))::(773,u (Fixed.word U 5))::
  lowerInputs L v

def extras (X : ℕ) (f : Data) (a : Request) :=
  upperInputs (lower X) (upper X f a) (checkpoint X (span f a))

def active (X : ℕ) (f : Data) (a : Request) :=
  Quick.words (lower X) (upper X f a) (Bounds.sumAcc (operand X) (span f a) 6)
    (a.word 0) (extras X f a)

def interval (X : ℕ) (f : Data) (a : Request) : Decision.Bounds :=
  ⟨lower X, upper X f a⟩

def quick (X : ℕ) (f : Data) (a : Request) :=
  Double.PTX.quick (interval X f a) (highBits a.coin)

def route (k X : ℕ) (f : Data) (a : Request) :=
  Quick.routed k (quick X f a) (active X f a)

theorem quick_ready (work : Buffer) (X : ℕ) (f : Data) (a : Request) :
    Live (coinRegs work X f a) (active X f a) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem quick_done (k X : ℕ) (f : Data) (a : Request) :
    Live (route k X f a) (Save.joined (DecisionFirst.FP.code (quick X f a))
      (checkpoint X (span f a))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem Input.roundLoad (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) :
    Load ((machine key draw work k heap).env headLane) stable M (.sp .param) 4 1310720
      (u k).toNat :=
  (Save.round h.ready hm.args headLane).transport args_stable (fun _ _ => rfl)

theorem Input.filter (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hU : upper X f a < 2^232)
    (hs : Abs s 1014 (coinRegs work X f a)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z (if quick X f a = none then 1122 else 4066) (route k X f a) := by
  have order : lower X ≤ upper X f a := by unfold lower upper; omega
  have ha : (Bounds.sumAcc (operand X) (span f a) 6).toNat % 2^32 =
      Fixed.word (upper X f a) 6 := by
    rw [← DecisionFirst.and_nat,Bounds.sumAcc_low,word_nat]
    rfl
  have hρ : ∀ b ∈ extras X f a, b.1 < 832 :=
    fun b e => of_decide_eq_true ((List.all_eq_true.mp
      (show (extras X f a).all (fun v => decide (v.1 < 832)) = true from rfl)) b e)
  have kmax := h.round
  have step := Quick.quickRoute (N := N) (Save.code_eq key draw work k heap headLane)
    (Save.window_eq key draw work k heap headLane) hU order ha (a.fits 0)
    (highBits a.coin) a.prefix (by omega) (h.roundLoad hm) hρ
    (hs.sub (Live.sub (quick_ready work X f a)))
  simp only [and_iff_left (show k ≠ 0 by omega)] at step
  exact step

theorem Input.route (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hU : upper X f a < 2^232)
    (hs : Abs s 531 (arrived work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z (if quick X f a = none then 1122 else 4066) (route k X f a) := by
  obtain ⟨b,p,hb⟩ := h.beginCoin (N := N) hm hs
  obtain ⟨z,q,hz⟩ := h.filter (N := Arrays.image (lower X) 256 a.coin.val 0 0 N) hm hU hb
  have both := p.follow q stable_ext basics_free
  simp only [blank,or_false] at both
  exact ⟨z,both,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
