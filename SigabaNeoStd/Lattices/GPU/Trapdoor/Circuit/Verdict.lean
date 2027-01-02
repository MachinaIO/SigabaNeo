import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.DecisionBounds

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Sum Gates
variable {C : Context} (p : Decide.Plan)

def comparison (a : Ram C) (i : ℕ) := a.array p.coinSlot p.coinStart 8 i

@[simp] theorem comparison_eq (a : Ram C) (i : ℕ) (r : C.Input) :
    (comparison p a i).read r = (Sample.inputs p (a.read r)).comparison i :=
  Ram.read_array ..

def ticket (a : Ram C) :=
  let c := comparison p a
  (((c 0).shl 128).add ((c 1).shl 64)).add (c 2)

theorem ticket_eq (a : Ram C) (r : C.Input) :
    (ticket p a).read r = (Sample.inputs p (a.read r)).ticket := by
  simp only [ticket,read_add,read_shl,comparison_eq,Decide.Data.ticket]

def exactCut (v : NatWire C) :=
  ofWord (Gates.cutoff (v.low 256) (.constant 64 0))

theorem exactCut_eq (v : NatWire C) (r : C.Input) (h : v.read r < 2^256) :
    (exactCut v).read r = Fixed.cutoff (v.read r) 0 := by
  exact Gates.cutoff_eq (by rw [bits_low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h])
    (by rw [Word.bits_constant]; rfl) (by decide)

def precise (a : Ram C) (x y : NatWire C) :=
  let t := ticket p a
  let no := Word.constant 2 0
  let yes := Word.constant 2 1
  let more := Word.constant 2 2
  let alt := if p.s.sampling.refinements = p.round then no
    else Word.choose (t.lt (exactCut (lower p x))) more no
  Word.choose (t.lt (exactCut (upper p x y))) yes alt

private theorem verdictCases (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if a then BitVec.ofNat 2 1 else if b then BitVec.ofNat 2 0 else
      if c then BitVec.ofNat 2 2 else BitVec.ofNat 2 0) =
    Binary.code (if a then some true else if b then some false else
      if c then none else some false) := by
  split_ifs <;> rfl

theorem precise_eq (a : Ram C) (x y : NatWire C) (r : C.Input) :
    (precise p a x y).bits r = Binary.code
      (p.precise (Sample.inputs p (a.read r)) (x.read r) (y.read r)) := by
  have hl : (lower p x).read r < 2^256 := by rw [lower_eq]; exact p.lower_lt _
  have hh : (upper p x y).read r < 2^256 := by rw [upper_eq]; exact p.hiBound_lt _ _
  simp only [precise,Word.bits_choose,test_lt,ticket_eq,exactCut_eq _ r hl,exactCut_eq _ r hh,
    lower_eq,upper_eq,decide_eq_true_eq,Decide.Plan.precise,Decide.Plan.value,
    Decide.Plan.threshold,apply_ite (fun v : Word C 2 ↦ v.bits r),Word.bits_constant]
  exact verdictCases _ _ _

def answer (a : Ram C) (x y : NatWire C) :=
  let q := quick p a x y
  if p.mode = .first then q else
    q.share (precise p a x y) fun j k ↦ Word.choose (Screening.tie j) k j

private theorem select_eq (m : Decide.Mode) (q v : Option Bool) :
    (if m = .first then Binary.code q else
      if q.isNone then Binary.code v else Binary.code q) =
        Binary.code (match m, q with | .refill,none => v | _,_ => q) := by
  cases m <;> cases q <;> simp

theorem answer_eq (a : Ram C) (x y : NatWire C) (r : C.Input) :
    (answer p a x y).bits r = Binary.code
      (p.answer (Sample.inputs p (a.read r)) (x.read r) (y.read r)
        (p.quick (Sample.inputs p (a.read r)) (x.read r) (y.read r))) := by
  unfold Decide.Plan.answer
  refine Eq.trans ?_ (select_eq p.mode _ _)
  unfold answer
  split
  · exact quick_eq ..
  · apply Word.share_eq
    intro D s j k hj hk
    rw [quick_eq] at hj
    rw [precise_eq] at hk
    rw [Word.bits_choose,Screening.tie_eq hj,hk,hj]

def word (x : NatWire C) (j : ℕ) := (x.shr (32*j)).clip 32

@[simp] theorem word_eq (x : NatWire C) (j : ℕ) (r : C.Input) :
    (word x j).read r = Fixed.word (x.read r) j := by rw [word,read_clip,read_shr]; rfl

def outcome (a : Ram C) (x y : NatWire C) :=
  let endNow := (Flag.lit (decide (p.mode = .first))).and ((lit 63).lt (word (low p x) 7))
  Word.choose endNow (.constant 2 0) (answer p a x y)

theorem outcome_eq (a : Ram C) (x y : NatWire C) (r : C.Input)
    (h : y.read r = p.tail (Sample.inputs p (a.read r)) (x.read r)) :
    (outcome p a x y).bits r = Binary.code
      (p.outcome (Sample.inputs p (a.read r)) (x.read r)) := by
  simp only [outcome,Word.bits_choose,Flag.test_and,Flag.test_lit,test_lt,read_lit,
    word_eq,low_eq,Bool.and_eq_true,decide_eq_true_eq,Word.bits_constant,
    answer_eq,h,Decide.Plan.outcome,Decide.Plan.early]
  split <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
