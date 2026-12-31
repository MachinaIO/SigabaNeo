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
set_option maxHeartbeats 1800000

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

/-- The registers that later instructions read without a change in 879 to 998. Register
`20-i` holds word `i` of the lower endpoint `x`, and registers 594 to 617 hold the words
of the contracted width `d`. -/
structure Rest where
  first : UInt64
  second : UInt64
  third : UInt64
  bottom : UInt64
  next : UInt64
  top : UInt64

/-- Registers on arrival at instruction 879. -/
def incoming (x d : ℕ) (r : Rest) : SymRegs :=
  [(4,1572864),(5,1572896),(6,r.first),(7,r.second),(8,r.third),(12,r.top),
    (13,u (Fixed.word x 7)),(14,u (Fixed.word x 6)),(15,u (Fixed.word x 5)),
    (16,u (Fixed.word x 4)),(17,u (Fixed.word x 3)),(18,u (Fixed.word x 2)),
    (19,u (Fixed.word x 1)),(20,u (Fixed.word x 0)),(21,r.next),(22,r.bottom),
    (594,u (Fixed.word d 0)),(597,u (Fixed.word d 1)),(600,u (Fixed.word d 2)),
    (603,u (Fixed.word d 3)),(606,u (Fixed.word d 4)),(609,u (Fixed.word d 5)),
    (612,u (Fixed.word d 6)),(617,u (Fixed.word d 7))]

/-- Registers on arrival at instruction 933. Register 778 keeps the whole accumulator of
word 6 and register 740 the zero-extended word 0 of the lower endpoint. -/
def summed (x d : ℕ) (r : Rest) : SymRegs :=
  (782,u (Fixed.word (x+d+256) 7))::(778,sumAcc x d 6)::(773,u (Fixed.word (x+d+256) 5))::
    (767,u (Fixed.word (x+d+256) 4))::(761,u (Fixed.word (x+d+256) 3))::
    (755,u (Fixed.word (x+d+256) 2))::(749,u (Fixed.word (x+d+256) 1))::
    (743,u (Fixed.word (x+d+256) 0))::(740,low32 (u (Fixed.word x 0)))::incoming x d r

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

variable {x d y : ℕ} {r : Rest} {s : Thread} {M m : Mem}

/-- Instructions 879 to 932 compute the upper endpoint and store the constant 256. -/
theorem upper (hs : Abs s 879 (incoming x d r)) :
    ∃ z, Lane (machine key draw work k heap) headLane blank M (Stack.image y 256 m)
        s z Stack.right ∧ Abs z 933 (summed x d r) := by
  let P := machine key draw work k heap
  have dev := layout key draw work k heap
  have put (i : ℕ) (hi : i < 16) (v : ℕ) (hv : v % 2^32 = Stack.words y 256 i) :=
    Stack.store (m := m) key draw work k heap hi hv
  obtain ⟨z,l,hz⟩ := Block.block (P := P) (t := headLane) (R := blank) (M := M)
    (N := Stack.image y 256 m) hs (dev.code _) (dev.window _) 54 []
    [Stack.field 8,Stack.field 9,Stack.field 10,Stack.field 11,Stack.field 12,
      Stack.field 13,Stack.field 14,Stack.field 15]
    (summed x d r) rfl (fun _ _ e => e.elim)
    ⟨put 8 (by decide) 256 rfl,put 9 (by decide) 0 rfl,put 10 (by decide) 0 rfl,
      put 11 (by decide) 0 rfl,put 12 (by decide) 0 rfl,put 13 (by decide) 0 rfl,
      put 14 (by decide) 0 rfl,put 15 (by decide) 0 rfl,
      congrArg some (sumTop_eq x d),rfl,congrArg some (sumAcc_word x d 5),
      congrArg some (sumAcc_word x d 4),congrArg some (sumAcc_word x d 3),
      congrArg some (sumAcc_word x d 2),congrArg some (sumAcc_word x d 1),
      congrArg some (sumAcc_word x d 0),by live⟩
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
