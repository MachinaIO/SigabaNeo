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
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Arrays (coinAddr lowAddr highAddr)
variable {Y L U : ℕ} {v : ℕ → UInt64}

/-- Values still live if a tie requires the next refill. In base two the registers
of accumulator words two to nine hold the operand itself. -/
def checkpoint (σ : Shape) (base X Y i : ℕ) : UInt64 :=
  if 11 ≤ i then u (Fixed.word Y (i-11))
  else match σ with
    | .binary =>
      if 2 ≤ i ∧ i < 10 then u (Fixed.word (operand base X) (i-2)) else u (Fixed.word X i)
    | .split => u (Fixed.word X i)

theorem complete_words (hb : σ = .binary → Decision.shift base = 0) (X Y : ℕ) :
    Save.Total (checkpoint σ base X Y) X Y := by
  constructor
  · intro i hi
    unfold checkpoint
    rw [ite_eq_right (by omega)]
    cases σ
    · dsimp only
      split
      · rw [word_small,operand_binary (hb rfl) X (by omega),Nat.sub_add_cancel (by omega)]
      · exact word_small _ _
    · exact word_small _ _
  · intro i _
    unfold checkpoint
    rw [ite_eq_left (by omega),show 11+i-11 = i by omega,word_small]

def addresses (σ : Shape) (v : ℕ → UInt64) : SymRegs :=
  (6,u coinAddr)::(7,u lowAddr)::(8,u highAddr)::Save.held σ v

def lowerInputs (σ : Shape) (L : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (σ.reg 801,u (Fixed.word L 0))::(σ.reg 800,u (Fixed.word L 1))::(σ.reg 799,u (Fixed.word L 2))::
  (σ.reg 798,u (Fixed.word L 3))::(σ.reg 797,u (Fixed.word L 4))::(σ.reg 796,u (Fixed.word L 5))::
  (σ.reg 802,u (Fixed.word L 6))::(σ.reg 795,u (Fixed.word L 7))::addresses σ v

def upperInputs (σ : Shape) (L U : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (σ.reg 743,u (Fixed.word U 0))::(σ.reg 749,u (Fixed.word U 1))::(σ.reg 755,u (Fixed.word U 2))::
  (σ.reg 761,u (Fixed.word U 3))::(σ.reg 767,u (Fixed.word U 4))::(σ.reg 773,u (Fixed.word U 5))::
  lowerInputs σ L v

def extras (σ : Shape) (base X : ℕ) (f : Data) (a : Request) :=
  upperInputs σ (lower base X) (upper base X f a) (checkpoint σ base X (span f a))

def active (σ : Shape) (base X : ℕ) (f : Data) (a : Request) :=
  Quick.words σ (lower base X) (upper base X f a)
    (Bounds.sumAcc (operand base X) (span f a) 6) (a.word 0) (extras σ base X f a)

def interval (base X : ℕ) (f : Data) (a : Request) : Decision.Bounds :=
  ⟨lower base X, upper base X f a⟩

def quick (base X : ℕ) (f : Data) (a : Request) :=
  Double.PTX.quick (interval base X f a) (highBits a.coin)

def route (σ : Shape) (base k X : ℕ) (f : Data) (a : Request) :=
  Quick.routed σ k (quick base X f a) (active σ base X f a)

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

theorem quick_ready (σ : Shape) (base w : ℕ) (work : Buffer) (X : ℕ) (f : Data) (a : Request) :
    Live (coinRegs σ base w work X f a) (active σ base X f a) := by
  cases σ <;> live

theorem quick_done (σ : Shape) (base k X : ℕ) (f : Data) (a : Request) :
    Live (route σ base k X f a) (Save.joined σ (DecisionFirst.FP.code (quick base X f a))
      (checkpoint σ base X (span f a))) := by
  cases σ <;> live

theorem Shape.Input.roundLoad (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) :
    Load ((σ.machine base w key draw work k heap).env headLane) stable M (.sp .param) 4 1310720
      (u k).toNat :=
  (Save.round h.ready hm.args headLane).transport args_stable (fun _ _ => rfl)

theorem Shape.Input.filter (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hU : upper base X f a < 2^232)
    (hs : Abs s (σ.pc 1014) (coinRegs σ base w work X f a)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z (if quick base X f a = none then (σ.pc 1122) else (σ.pc 4066)) (route σ base k X f a) :=
          by
  shapes σ <;>
  · have order : lower base X ≤ upper base X f a := by unfold lower upper; omega
    have ha : (Bounds.sumAcc (operand base X) (span f a) 6).toNat % 2^32 =
        Fixed.word (upper base X f a) 6 := by
      rw [← DecisionFirst.and_nat,Bounds.sumAcc_low,word_nat]
      rfl
    have hρ : ∀ b ∈ extras σ base X f a, b.1 < (σ.reg 832) :=
      fun b e => of_decide_eq_true ((List.all_eq_true.mp
        (show (extras σ base X f a).all (fun v => decide (v.1 < (σ.reg 832))) = true from rfl)) b e)
    have kmax := h.round
    have step := Quick.quickRoute (N := N) (Save.code_eq σ base w key draw work k heap headLane)
      (Save.window_eq σ base w key draw work k heap headLane) hU order ha (a.fits 0)
      (highBits a.coin) a.prefix (by omega) (h.roundLoad hm) hρ
      (hs.sub (Live.sub (quick_ready σ base w work X f a)))
    simp only [and_iff_left (show k ≠ 0 by omega)] at step
    exact step

theorem Shape.Input.route (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hU : upper base X f a < 2^232)
    (hs : Abs s (σ.pc 531) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane externalByte M (Arrays.image (lower base X) 256 a.coin.val 0 0 N)
      s z basics ∧ Abs z (if quick base X f a = none then (σ.pc 1122) else (σ.pc 4066))
          (route σ base k X f a) := by
  obtain ⟨b,p,hb⟩ := h.beginCoin (N := N) hm hs
  obtain ⟨z,q,hz⟩ := h.filter (N := Arrays.image (lower base X) 256 a.coin.val 0 0 N) hm hU hb
  have both := p.follow q stable_ext basics_free
  simp only [blank,or_false] at both
  exact ⟨z,both,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
