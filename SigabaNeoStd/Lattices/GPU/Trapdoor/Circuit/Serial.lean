import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! Fuse successive octets into a single sweep of the tape. A rejected
prefix consumes only proposal words. An exact test consumes three more
words at the first undecided lane. Each start position is visited at
most once, regardless of the number of ballots. -/

open Compiled Compiled.Gadget
variable {p : Plan} (a : Draw p) (j : ℕ)

def after := j+a.pace
def nextPos := if (a.quick j 0).isNone then after a j+3 else after a j
def resolve := (a.test j 0).accept (a.word (after a j+0)) (a.word (after a j+1))
  (a.word (after a j+2))
def keep := (a.quick j 0).getD (resolve a j)
def result : Digit := ⟨(a.offer j 0).value,nextPos a j⟩

theorem pace : 0 < a.pace := by
  unfold Draw.pace Stage.step Shape.stepWords
  split <;> decide

theorem advance : j < nextPos a j := by
  have := pace a
  unfold nextPos after
  split <;> omega

def serial (a : Draw p) (j : ℕ) : Option Digit :=
  if _h : after a j ≤ p.limit then
    if nextPos a j ≤ p.limit then
      if keep a j then some (result a j) else serial a (nextPos a j)
    else none
  else none
termination_by p.limit-j
decreasing_by
  have := advance a j
  have := pace a
  unfold after at _h
  omega

theorem end_eq (h : ¬ after a j ≤ p.limit) : serial a j = none := by
  rw [serial,dite_eq_right h]

private theorem offset (i : ℕ) :
    a.offer (a.index j i) 0 = a.offer j i ∧
    a.quick (a.index j i) 0 = a.quick j i ∧ a.test (a.index j i) 0 = a.test j i := by
  have e : a.index (a.index j i) 0 = a.index j i := by rw [Draw.index,mul_zero,add_zero]
  simp only [Draw.test,Draw.quick,Draw.distance,Draw.delta,Draw.offer,Draw.first,
    Draw.extra,Draw.fits,e]
  repeat' constructor

private theorem refused (h : a.quick j 0 = some false) :
    serial a j = serial a (after a j) := by
  by_cases h' : after a j ≤ p.limit
  · rw [serial,dite_eq_left h']
    simp only [nextPos,keep,h,Option.isNone_some,Bool.false_eq_true,ite_false,
      ite_eq_left h',Option.getD_some]
  · rw [end_eq a j h',end_eq _ _ (by unfold after at *;omega)]

private theorem skipPrefix (n : ℕ) (hn : n ≤ a.winner j) :
    serial a j = serial a (a.index j n) := by
  induction n with
  | zero => rw [Draw.index,mul_zero,add_zero]
  | succ n ih =>
    have hl : n < a.winner j := hn
    have bit := (Lanes.first_spec (Lanes.ballot (a.vote j) 8) 8).2.1 n hl
    rw [Lanes.ballot_bit _ _ n (hl.trans_le (a.winner_le j)),Draw.vote,
      decide_eq_false_iff_not,not_not] at bit
    rw [ih hl.le,refused a _ ((offset a j n).2.1.trans bit)]
    rw [after,Draw.index,Draw.index,mul_add,mul_one,Nat.add_assoc]

private theorem found (hw : a.winner j < 8) : after a (a.index j (a.winner j)) ≤ p.limit := by
  have hit := (Lanes.first_spec (Lanes.ballot (a.vote j) 8) 8).2.2 hw
  change (Lanes.ballot (a.vote j) 8).testBit (a.winner j) = true at hit
  rw [Lanes.ballot_bit _ _ _ hw,Draw.vote,decide_eq_true_eq] at hit
  by_contra miss
  have e : ¬ a.fits j (a.winner j) := miss
  have z : bucket (Candidate.bitsOf 0) = none := by simp [bucket,Candidate.bitsOf]
  apply hit
  simp only [Draw.quick,Screen.positional,Draw.offer,Draw.first,ite_eq_right e,
    Candidate.sample,z,Double.PTX.test,true_or,ite_true]

private theorem matchWinner :
    nextPos a (a.index j (a.winner j)) = a.advance j ∧
    keep a (a.index j (a.winner j)) = a.accept j (a.winner j) ∧
    result a (a.index j (a.winner j)) = a.accepted j := by
  have pos : after a (a.index j (a.winner j)) = a.used j := by
    rw [after,Draw.used,Draw.index,Draw.index,mul_add,mul_one,Nat.add_assoc]
  obtain ⟨e,f,g⟩ := offset a j (a.winner j)
  simp only [result,keep,nextPos,resolve,e,f,g,pos,Draw.accepted,Draw.advance,Draw.tied,
    Draw.accept,Draw.resolve,Draw.suffix]
  repeat' constructor

theorem run_eq (fuel : ℕ) (hf : p.limit ≤ j+fuel) : a.run fuel j = serial a j := by
  have hp := pace a
  induction fuel generalizing j with
  | zero =>
    rw [Draw.run,end_eq _ _ (by unfold after;omega)]
  | succ n ih =>
    rw [Draw.run]
    split
    · rename_i avail
      rw [skipPrefix a j _ le_rfl]
      split
      · rename_i hw
        rw [hw,Draw.index,mul_comm a.pace]
        exact ih _ (by omega)
      rename_i hw
      have hit := found a j (lt_of_le_of_ne (a.winner_le j) hw)
      obtain ⟨eq,ke,re⟩ := matchWinner a j
      have inc : j < a.advance j := by
        rw [← eq]
        exact lt_of_le_of_lt (Nat.le_add_right ..) (advance a _)
      have used : a.used j ≤ p.limit := by
        simpa only [after,Draw.used,Draw.index,mul_add,mul_one,Nat.add_assoc] using hit
      have miss : (a.tied j && decide (p.limit < a.used j+3)) = true ↔
          ¬ a.advance j ≤ p.limit := by
        rw [Bool.and_eq_true,decide_eq_true_eq,Draw.advance]
        split <;> simp [*]
      rw [serial,dite_eq_left hit,eq,ke,re]
      by_cases l : a.advance j ≤ p.limit
      · rw [ite_eq_right (mt miss.mp (not_not.mpr l)),ite_eq_left l,ih _ (by omega)]
      · rw [ite_eq_left (miss.mpr l),ite_eq_right l]
    · rename_i stop
      exact (end_eq a j stop).symm

theorem sample_eq : a.sample j = serial a j := run_eq a j _ (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
