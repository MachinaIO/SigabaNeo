import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ballots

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

/-- The subtraction of instruction 402 or 2860 does not wrap and gives the winner. -/
theorem index_sub (hg : g+8 ≤ 32) (hw : winner V g < 8) :
    Lanes.index (masked V g) - g = winner V g := by
  rw [index_masked hg hw,Nat.add_sub_cancel_left]

/-- On a group inside the warp the winner is the value that `Lanes.selected` computes. -/
theorem winner_selected (V : ℕ) (hg : g+8 ≤ 32) :
    (if masked V g = 0 then 8 else Lanes.index (masked V g) - g) = winner V g := by
  by_cases hz : masked V g = 0
  · rw [ite_eq_left hz,masked_eq_zero.mp hz]
  · rw [ite_eq_right hz,index_sub hg (masked_ne_zero.mp hz)]

/-! ## Ballots given by their votes -/

/-- The winner of a `Lanes.ballot` in terms of the votes of the group. -/
theorem winner_ballot_spec (f : ℕ → Bool) (hn : g+8 ≤ n) :
    winner (Lanes.ballot f n) g ≤ 8 ∧
      (∀ j < winner (Lanes.ballot f n) g, f (g+j) = false) ∧
      (winner (Lanes.ballot f n) g < 8 → f (g+winner (Lanes.ballot f n) g) = true) := by
  obtain ⟨le,low,hit⟩ := winner_spec (Lanes.ballot f n) g
  refine ⟨le,fun j hj => ?_,fun h => ?_⟩
  · rw [← Lanes.ballot_bit f n (g+j) (by omega)]
    exact low j hj
  · rw [← Lanes.ballot_bit f n _ (by omega)]
    exact hit h

theorem winner_ballot_unique (f : ℕ → Bool) (hn : g+8 ≤ n) (hj : j ≤ 8)
    (low : ∀ i < j, f (g+i) = false) (hit : j < 8 → f (g+j) = true) :
    winner (Lanes.ballot f n) g = j :=
  winner_unique hj
    (fun i hi => (Lanes.ballot_bit f n (g+i) (by omega)).trans (low i hi))
    (fun h => (Lanes.ballot_bit f n (g+j) (by omega)).trans (hit h))

/-- The winner of a whole-warp ballot is the first set bit of the ballot of the group. -/
theorem winner_ballot (f : ℕ → Bool) (hn : g+8 ≤ n) :
    winner (Lanes.ballot f n) g = Lanes.first (Lanes.ballot (fun j => f (g+j)) 8) 8 := by
  obtain ⟨le,low,hit⟩ := Lanes.first_spec (Lanes.ballot (fun j => f (g+j)) 8) 8
  refine winner_ballot_unique f hn le (fun i hi => ?_) (fun h => ?_)
  · rw [← Lanes.ballot_bit (fun j => f (g+j)) 8 i (by omega)]
    exact low i hi
  · rw [← Lanes.ballot_bit (fun j => f (g+j)) 8 _ h]
    exact hit h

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

/-- The winner of the ballot of a meeting in terms of the votes of the lanes. -/
theorem winner_vote_spec (i : Offers) (g : ℕ) :
    winner (voteOf .ballot i) g ≤ 8 ∧
      (∀ j < winner (voteOf .ballot i) g, Lanes.vote i (g+j) = false) ∧
      (winner (voteOf .ballot i) g < 8 →
        Lanes.vote i (g+winner (voteOf .ballot i) g) = true) := by
  obtain ⟨le,low,hit⟩ := winner_spec (voteOf .ballot i) g
  exact ⟨le,fun j hj => (vote_bit i _).symm.trans (low j hj),
    fun h => (vote_bit i _).symm.trans (hit h)⟩

theorem winner_vote_unique (i : Offers) (hj : j ≤ 8)
    (low : ∀ a < j, Lanes.vote i (g+a) = false) (hit : j < 8 → Lanes.vote i (g+j) = true) :
    winner (voteOf .ballot i) g = j :=
  winner_unique hj (fun a ha => (vote_bit i _).trans (low a ha))
    (fun h => (vote_bit i _).trans (hit h))

/-- The winner of the ballot when lane `g+j` votes `f j`. -/
theorem winner_vote (i : Offers) (f : ℕ → Bool) (h : ∀ j < 8, Lanes.vote i (g+j) = f j) :
    winner (voteOf .ballot i) g = Lanes.first (Lanes.ballot f 8) 8 := by
  obtain ⟨le,low,hit⟩ := Lanes.first_spec (Lanes.ballot f 8) 8
  refine winner_vote_unique i le (fun a ha => ?_) (fun hw => ?_)
  · rw [h a (by omega),← Lanes.ballot_bit f 8 a (by omega)]
    exact low a ha
  · rw [h _ hw,← Lanes.ballot_bit f 8 _ hw]
    exact hit hw

/-- When every lane of the group votes exactly on an active probe, the
compiled winner is the winner of the lane model. -/
theorem winner_slot (i : Offers) (c : Lanes.Cursor) {ε : ENNReal} {m : ℕ}
    {trial : PMF (Option ℤ)} (slot : SigabaNeo.Lattices.Trapdoor.MP12.Stream.Slot ε m trial)
    (h : ∀ j < 8, Lanes.vote i (g+j) = Lanes.active (Lanes.probe c slot j)) :
    winner (voteOf .ballot i) g = Lanes.winner c slot :=
  winner_vote i _ h

/-! ## The two words of the candidate value -/

/-- `unpack` splits the 64-bit value into words that `pack` joins again. -/
theorem words_cat (x : UInt64) : cat 32 (bits x.toNat 32 32) (bits x.toNat 0 32) = x.toNat := by
  have lt := x.toNat_lt
  unfold cat bits
  omega

/-- The high word carries the sign of the 64-bit value. -/
theorem words_signed (x : UInt64) :
    Lachesis.toInt 64 x.toNat =
      Lachesis.toInt 32 (bits x.toNat 32 32) * 2^32 + (bits x.toNat 0 32 : ℕ) := by
  have lt := x.toNat_lt
  unfold Lachesis.toInt bits
  split_ifs <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
