import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot

/-!
# The winning lane of an eight-lane group of `gadget_kernel`

After the vote of a round, `GadgetStream::sample` masks the ballot with the
eight lanes of its coefficient and takes the lowest set bit. The mask is
`255 << g`, where `g` is the position of the first lane of the group inside
its warp. The compiled code reverses the masked ballot, counts the leading
zeros with `bfind.shiftamt` and subtracts `g`.

`winner V g` is the offset of the first lane of the group that votes in the
ballot `V`. It is 8 when no lane of the group votes. Bits of `V` outside the
group, among them bits beyond the warp, do not matter. The statements apply
to any natural number `V`, to `Lanes.ballot` and to the ballot `voteOf
.ballot` of a meeting.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
open Lachesis SigabaNeo.Lattices.GPU.Trapdoor

variable {V g j n : ℕ}

/-- The ballot restricted to the eight lanes from position `g`. -/
def masked (V g : ℕ) := V &&& Lanes.mask g

/-- Offset of the first voting lane of the group at position `g`, or 8. -/
def winner (V g : ℕ) := Lanes.first (V >>> g) 8

theorem mask_eq (g : ℕ) : Lanes.mask g = 255*2^g := by
  rw [Lanes.mask,Nat.shiftLeft_eq]
  rfl

theorem mask_lt (hg : g+8 ≤ 32) : Lanes.mask g < 2^32 := by
  have pow : 2^g ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [mask_eq]
  omega

theorem masked_lt (V : ℕ) (hg : g+8 ≤ 32) : masked V g < 2^32 :=
  lt_of_le_of_lt Nat.and_le_right (mask_lt hg)

theorem masked_bit (V g i : ℕ) :
    (masked V g).testBit i = (V.testBit i && decide (g ≤ i ∧ i < g+8)) := by
  rw [masked,Nat.testBit_and,Lanes.mask_bit]

/-- The masked ballot depends only on the bits of the vote that cover the group. -/
theorem masked_mod (V : ℕ) (hn : g+8 ≤ n) : masked (V % 2^n) g = masked V g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [masked_bit,masked_bit,Nat.testBit_mod_two_pow]
  by_cases hi : g ≤ i ∧ i < g+8
  · rw [decide_eq_true (show i < n by omega),Bool.true_and]
  · rw [decide_eq_false hi,Bool.and_false,Bool.and_false]

private theorem bit (V g j : ℕ) : (V >>> g).testBit j = V.testBit (g+j) :=
  Nat.testBit_shiftRight V

/-- The winner is the first lane of the group whose bit is set. -/
theorem winner_spec (V g : ℕ) :
    winner V g ≤ 8 ∧ (∀ j < winner V g, V.testBit (g+j) = false) ∧
      (winner V g < 8 → V.testBit (g+winner V g) = true) := by
  obtain ⟨le,low,hit⟩ := Lanes.first_spec (V >>> g) 8
  exact ⟨le,fun j hj => (bit V g j).symm.trans (low j hj),
    fun h => (bit V g _).symm.trans (hit h)⟩

theorem winner_le (V g : ℕ) : winner V g ≤ 8 := (winner_spec V g).1

/-- The three properties of `winner_spec` determine the winner. -/
theorem winner_unique (hj : j ≤ 8) (low : ∀ i < j, V.testBit (g+i) = false)
    (hit : j < 8 → V.testBit (g+j) = true) : winner V g = j := by
  obtain ⟨le,low',hit'⟩ := winner_spec V g
  rcases lt_trichotomy (winner V g) j with h|h|h
  · have a := hit' (by omega)
    rw [low _ h] at a
    cases a
  · exact h
  · have a := hit (by omega)
    rw [low' _ h] at a
    cases a

/-- The winner of a group without a voting lane is 8. -/
theorem winner_none (low : ∀ i < 8, V.testBit (g+i) = false) : winner V g = 8 :=
  winner_unique le_rfl low fun h => absurd h (lt_irrefl _)

/-- The winner is lane `j` of the group once `j` votes and no earlier lane does. -/
theorem winner_first (hj : j < 8) (hit : V.testBit (g+j) = true)
    (low : ∀ i < j, V.testBit (g+i) = false) : winner V g = j :=
  winner_unique hj.le low fun _ => hit

/-- Bits of the vote beyond the group do not change the winner. -/
theorem winner_mod (V : ℕ) (hn : g+8 ≤ n) : winner (V % 2^n) g = winner V g := by
  obtain ⟨le,low,hit⟩ := winner_spec V g
  refine winner_unique le (fun i hi => ?_) (fun h => ?_)
  · rw [Nat.testBit_mod_two_pow,low i hi,Bool.and_false]
  · rw [Nat.testBit_mod_two_pow,hit h,decide_eq_true (show g+winner V g < n by omega)]
    rfl

/-- The zero test of the masked ballot finds exactly the groups without a vote. -/
theorem masked_eq_zero : masked V g = 0 ↔ winner V g = 8 := by
  obtain ⟨le,low,hit⟩ := winner_spec V g
  constructor
  · intro hz
    by_contra hne
    have a := hit (by omega)
    have b : (masked V g).testBit (g+winner V g) = true := by
      rw [masked_bit,a,decide_eq_true (by omega)]
      rfl
    rw [hz,Nat.zero_testBit] at b
    cases b
  · intro h8
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit,masked_bit]
    by_cases hi : g ≤ i ∧ i < g+8
    · have a := low (i-g) (by omega)
      rw [Nat.add_sub_of_le hi.1] at a
      rw [a,Bool.false_and]
    · rw [decide_eq_false hi,Bool.and_false]

theorem masked_ne_zero : masked V g ≠ 0 ↔ winner V g < 8 := by
  have le := winner_le V g
  rw [Ne,masked_eq_zero]
  omega

/-- `brev` and `bfind.shiftamt` on a nonzero masked ballot give the position
of the winning lane inside the warp. -/
theorem index_masked (hg : g+8 ≤ 32) (hw : winner V g < 8) :
    Lanes.index (masked V g) = g + winner V g := by
  obtain ⟨_,low,hit⟩ := winner_spec V g
  refine Lanes.index_eq (by omega) ?_ fun i hi => ?_
  · rw [masked_bit,hit hw,decide_eq_true (by omega)]
    rfl
  · rw [masked_bit]
    by_cases hl : g ≤ i
    · have a := low (i-g) (by omega)
      rw [Nat.add_sub_of_le hl] at a
      rw [a,Bool.false_and]
    · rw [decide_eq_false (fun h => hl h.1),Bool.and_false]

/-- Subtracting the group offset gives the winning lane without wrapping. -/
theorem index_sub (hg : g+8 ≤ 32) (hw : winner V g < 8) :
    Lanes.index (masked V g) - g = winner V g := by
  rw [index_masked hg hw,Nat.add_sub_cancel_left]

/-- On a group inside the warp the winner is the value that `Lanes.selected` computes. -/
theorem winner_selected (V : ℕ) (hg : g+8 ≤ 32) :
    (if masked V g = 0 then 8 else Lanes.index (masked V g) - g) = winner V g := by
  by_cases hz : masked V g = 0
  · rw [ite_eq_left hz,masked_eq_zero.mp hz]
  · rw [ite_eq_right hz,index_sub hg (masked_ne_zero.mp hz)]

/-! ## The ballot of a meeting -/

theorem vote_lt (i : Offers) : voteOf .ballot i < 2^32 := by
  rw [Lanes.vote_eq]
  exact Lanes.ballot_bound _ _

/-- Bit `j` of the ballot is the vote of lane `j`. Lanes beyond the warp cast no vote. -/
theorem vote_bit (i : Offers) (j : ℕ) : (voteOf .ballot i).testBit j = Lanes.vote i j := by
  by_cases hj : j < 32
  · rw [Lanes.vote_eq,Lanes.ballot_bit _ _ _ hj]
  · rw [Nat.testBit_lt_two_pow ((vote_lt i).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))),Lanes.vote,dite_eq_right hj]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
