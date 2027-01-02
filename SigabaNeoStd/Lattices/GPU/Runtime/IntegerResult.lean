import SigabaNeoStd.Lattices.GPU.Runtime.IntegerRound

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

open LongWord

namespace Input
variable (v : Input) (i : ℕ)
def flush := v.sameAs i v.words || v.boolean
def firstBit := v.boolean && !v.sameAs i v.words && v.nonzeroAt i v.words
def finalRegs (L : PtxHeapLayout v.arity 1) : Bindings :=
  [(768,IntOp.bit v.boolean),(746,(v.sameAs i v.words).toNat),(745,(v.nonzeroAt i v.words).toNat)]
    ++ v.decodeRegs i L
def writing (L : PtxHeapLayout v.arity 1) := point 979 (v.finalRegs i L)
def clearing (L : PtxHeapLayout v.arity 1) (j : ℕ) :=
  if j < v.words then point 973 ([(773,j),(772,0)] ++ v.finalRegs i L)
  else v.writing i L
end Input

theorem decoded_eq (h : Valid v) (yes : v.decode = true) (i : ℕ) :
    v.decoded i = if v.flush i then (v.firstBit i).toNat else v.nearest i := by
  obtain ⟨pos,fit⟩ := h.target yes
  have lo : v.before i < v.plaintext := (h.stream i).lower pos
  have le : v.nearest i ≤ v.plaintext := by rw [Input.nearest];have := bit_le v i;omega
  have eq : v.sameAs i v.words = decide (v.nearest i = v.plaintext) := same_all (le.trans_lt fit) fit
  have nz : v.nonzeroAt i v.words = !decide (v.nearest i = 0) := by
    rw [Input.nonzeroAt,same_all (le.trans_lt fit) (pos.trans fit)]
  have er : v.rounded i = v.nearest i%v.plaintext := rfl
  rw [Input.decoded,er,Input.flush,Input.firstBit,eq,nz]
  rcases Nat.eq_or_lt_of_le le with e|lt
  · simp [e]
  · rw [decide_eq_false lt.ne,Nat.mod_eq_of_lt lt]
    cases v.boolean <;> simp [ne_eq]

def shouldKeep (a b : Bool) :=
  let x := IntOp.choose 1 0 (AluOp.apply (.setp .ne 64 true) [b.toNat,0])
  IntOp.taken (AluOp.apply (.setp .eq 16 true) [AluOp.apply (.or 16) [a.toNat,x],0])

theorem keepTest (a b : Bool) : shouldKeep a b = !(a || b) := by
  cases a <;> cases b <;> rfl

def resultWord (a b c : Bool) :=
  let eq := AluOp.apply (.setp .eq 16 true) [a.toNat,0]
  let nz := AluOp.apply (.setp .ne 16 true) [c.toNat,0]
  IntOp.choose 1 0 (both (both (IntOp.bit b) eq) nz)

theorem result_eq (a b c : Bool) : resultWord a b c = (b && !a && c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem setBit (o : words v M i 0) (b : Bool) :
    words v (replace v M i 0 b.toNat) i b.toNat := by
  refine ⟨keptSign o.1 ..,?_⟩
  intro j hj
  have l := bool_lt b
  by_cases e : j = 0
  · subst j
    rw [Digits.digit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt l]
    exact setWord _ _ _ _ l
  · have lt : b.toNat < B^j :=
      l.trans_le (by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < B) (show 1 ≤ j by omega))
    have q : Digits.digit B b.toNat j = Digits.digit B 0 j := by
      simp only [Digits.digit,Nat.div_eq_of_lt lt,Nat.zero_div]
    rw [q];exact keptWord (o.2 j hj) e _


end SigabaNeo.Lattices.GPU.Runtime.Integers
