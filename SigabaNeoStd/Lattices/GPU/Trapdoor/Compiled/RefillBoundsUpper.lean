import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsStack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsWords

/-!
# Instructions 879 to 932 of decision_refill_kernel

The leader adds the contracted width, the lower endpoint and 256, and writes the eight
words of the constant 256 into the second array of its local frame.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

/-- The registers that later instructions read without a change in 879 to 998. In base
two register `20-i` holds word `i` of the lower endpoint `x`. Registers 594 to 617 hold
the words of the contracted width `d`. -/
structure Rest where
  first : UInt64
  second : UInt64
  third : UInt64
  bottom : UInt64
  next : UInt64
  top : UInt64

/-- The 64-bit registers of the split shape. Register 501 and register 557
hold the unshifted pairs of the lowest and of the highest word. Registers
502, 563, 566, 569, 572, 575 and 577 hold the shifted pairs of words zero
to six. Registers 20 down to 13 keep the accumulator. -/
structure Wide where
  low : UInt64
  top : UInt64
  word : ℕ → UInt64
  kept : ℕ → UInt64

/-- The wide registers represent the lower endpoint `x` at shift `s`. -/
structure Wide.Fits (c : Wide) (s x : ℕ) : Prop where
  word : ∀ k < 7, c.word k &&& 4294967295 = low32 (u (Fixed.word x k))
  low : shrw 64 c.low (u s) = c.word 0
  top : low32 (shrw 64 c.top (u s)) = u (Fixed.word x 7)

/-- Registers on arrival at instruction 879. -/
def incoming (σ : Shape) (x d : ℕ) (r : Rest) (c : Wide) : SymRegs :=
  match σ with
  | .binary =>
    [(4,1572864),(5,1572896),(6,r.first),(7,r.second),(8,r.third),(12,r.top),
      (13,u (Fixed.word x 7)),(14,u (Fixed.word x 6)),(15,u (Fixed.word x 5)),
      (16,u (Fixed.word x 4)),(17,u (Fixed.word x 3)),(18,u (Fixed.word x 2)),
      (19,u (Fixed.word x 1)),(20,u (Fixed.word x 0)),(21,r.next),(22,r.bottom),
      (594,u (Fixed.word d 0)),(597,u (Fixed.word d 1)),(600,u (Fixed.word d 2)),
      (603,u (Fixed.word d 3)),(606,u (Fixed.word d 4)),(609,u (Fixed.word d 5)),
      (612,u (Fixed.word d 6)),(617,u (Fixed.word d 7))]
  | .split =>
    [(4,1572864),(5,1572896),(6,r.first),(7,r.second),(8,r.third),(12,r.top),
      (13,c.kept 7),(14,c.kept 6),(15,c.kept 5),(16,c.kept 4),(17,c.kept 3),(18,c.kept 2),
      (19,c.kept 1),(20,c.kept 0),(21,r.next),(22,r.bottom),
      (501,c.low),(502,c.word 0),(557,c.top),(563,c.word 1),(566,c.word 2),(569,c.word 3),
      (572,c.word 4),(575,c.word 5),(577,c.word 6),
      (665,u (Fixed.word d 0)),(668,u (Fixed.word d 1)),(671,u (Fixed.word d 2)),
      (674,u (Fixed.word d 3)),(677,u (Fixed.word d 4)),(680,u (Fixed.word d 5)),
      (683,u (Fixed.word d 6)),(688,u (Fixed.word d 7))]

/-- Registers on arrival at instruction 933. Register 778 keeps the whole accumulator of
word 6 and registers 740, 746, 752, 758, 764, 770 and 776 the zero-extended words of
the lower endpoint. -/
def summed (σ : Shape) (x d : ℕ) (r : Rest) (c : Wide) : SymRegs :=
  (σ.reg 782,u (Fixed.word (x+d+256) 7))::(σ.reg 778,sumAcc x d 6)::
    (σ.reg 773,u (Fixed.word (x+d+256) 5))::
    (σ.reg 767,u (Fixed.word (x+d+256) 4))::(σ.reg 761,u (Fixed.word (x+d+256) 3))::
    (σ.reg 755,u (Fixed.word (x+d+256) 2))::(σ.reg 749,u (Fixed.word (x+d+256) 1))::
    (σ.reg 743,u (Fixed.word (x+d+256) 0))::
    (σ.reg 776,low32 (u (Fixed.word x 6)))::(σ.reg 770,low32 (u (Fixed.word x 5)))::
    (σ.reg 764,low32 (u (Fixed.word x 4)))::(σ.reg 758,low32 (u (Fixed.word x 3)))::
    (σ.reg 752,low32 (u (Fixed.word x 2)))::(σ.reg 746,low32 (u (Fixed.word x 1)))::
    (σ.reg 740,low32 (u (Fixed.word x 0)))::incoming σ x d r c

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

variable {x d y : ℕ} {r : Rest} {c : Wide} {s : Thread} {M m : Mem}

/-- Instructions 879 to 932 compute the upper endpoint and store the constant 256. -/
theorem upper (hf : σ = .split → c.Fits (Decision.shift base) x)
    (hs : Abs s (σ.pc 879) (incoming σ x d r c)) :
    ∃ z, Lane (σ.machine base w key draw work k heap) headLane blank M (Stack.image y 256 m)
        s z Stack.right ∧ Abs z (σ.pc 933) (summed σ x d r c) := by
  let P := σ.machine base w key draw work k heap
  have dev := σ.layout base w key draw work k heap
  have put (i : ℕ) (hi : i < 16) (v : ℕ) (hv : v % 2^32 = Stack.words y 256 i) :=
    Stack.store (m := m) σ base w key draw work k heap hi hv
  obtain ⟨z,l,hz⟩ : ∃ z, Lane P headLane blank M (Stack.image y 256 m) s z
      (written [Stack.field 8,Stack.field 9,Stack.field 10,Stack.field 11,Stack.field 12,
        Stack.field 13,Stack.field 14,Stack.field 15]) ∧
      Abs z (σ.pc 933) (summed σ x d r c) := by
    cases σ
    · exact Block.block (P := P) (t := headLane) (R := blank) (M := M)
        (N := Stack.image y 256 m) hs (dev.code _) (dev.window _) 54 []
        [Stack.field 8,Stack.field 9,Stack.field 10,Stack.field 11,Stack.field 12,
          Stack.field 13,Stack.field 14,Stack.field 15]
        (summed .binary x d r c) rfl (fun _ _ e => e.elim)
        ⟨put 8 (by decide) 256 rfl,put 9 (by decide) 0 rfl,put 10 (by decide) 0 rfl,
          put 11 (by decide) 0 rfl,put 12 (by decide) 0 rfl,put 13 (by decide) 0 rfl,
          put 14 (by decide) 0 rfl,put 15 (by decide) 0 rfl,
          congrArg some (sumTop_eq x d),rfl,congrArg some (sumAcc_word x d 5),
          congrArg some (sumAcc_word x d 4),congrArg some (sumAcc_word x d 3),
          congrArg some (sumAcc_word x d 2),congrArg some (sumAcc_word x d 1),
          congrArg some (sumAcc_word x d 0),by live⟩
    · have fit := hf rfl
      let Z : ℕ → UInt64 := fun k => c.word k &&& 4294967295
      have hz : ∀ k < 7, Z k = low32 (u (Fixed.word x k)) := fit.word
      have top : low32
          (u (Fixed.word d 7) + low32 (low32 (shrw 64 c.top (u (Decision.shift base))) +
          low32 (shrw 64 (sumAccW Z d 6) 32))) = u (Fixed.word (x+d+256) 7) := sumTopW hz fit.top
      have last : sumAccW Z d 6 = sumAcc x d 6 := sumAccW_eq hz 6 (by decide)
      have acc (k : ℕ) (hk : k < 7) : low32 (sumAccW Z d k) = u (Fixed.word (x+d+256) k) :=
        sumAccW_word hz k hk
      exact Block.block (P := P) (t := headLane) (R := blank) (M := M)
        (N := Stack.image y 256 m) hs (dev.code _) (dev.window _) 56 []
        [Stack.field 8,Stack.field 9,Stack.field 10,Stack.field 11,Stack.field 12,
          Stack.field 13,Stack.field 14,Stack.field 15]
        (summed .split x d r c) rfl (fun _ _ e => e.elim)
        (Immediate.step (k := Decision.shift base)
          (lt_of_le_of_lt (Decision.shift_le base) (by decide)) rfl rfl
        ⟨put 8 (by decide) 256 rfl,put 9 (by decide) 0 rfl,put 10 (by decide) 0 rfl,
          put 11 (by decide) 0 rfl,put 12 (by decide) 0 rfl,put 13 (by decide) 0 rfl,
          put 14 (by decide) 0 rfl,put 15 (by decide) 0 rfl,
          congrArg some top,
          congrArg some last,
          congrArg some (acc 5 (by decide)),
          congrArg some (acc 4 (by decide)),
          congrArg some (acc 3 (by decide)),
          congrArg some (acc 2 (by decide)),
          congrArg some (acc 1 (by decide)),
          congrArg some (acc 0 (by decide)),
          congrArg some (fit.word 6 (by decide)),congrArg some (fit.word 5 (by decide)),
          congrArg some (fit.word 4 (by decide)),congrArg some (fit.word 3 (by decide)),
          congrArg some (fit.word 2 (by decide)),congrArg some (fit.word 1 (by decide)),
          congrArg some (fit.word 0 (by decide)),by live⟩)
  refine ⟨z,?_,hz⟩
  convert l using 1
  funext a
  simp only [written,blank,or_false,Stack.right]
  apply propext
  constructor
  · rintro ⟨i,hi,e⟩
    interval_cases i <;> simp only [e,true_or,or_true]
  · rintro (e|e|e|e|e|e|e|e)
    exacts [⟨0,by decide,e⟩,⟨1,by decide,e⟩,⟨2,by decide,e⟩,⟨3,by decide,e⟩,
      ⟨4,by decide,e⟩,⟨5,by decide,e⟩,⟨6,by decide,e⟩,⟨7,by decide,e⟩]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
