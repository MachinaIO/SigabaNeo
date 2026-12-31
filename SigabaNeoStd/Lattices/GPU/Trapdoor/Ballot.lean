import SigabaNeoStd.Lattices.GPU.Trapdoor.Lanes

/-!
# Warp instructions used by the Gaussian samplers

The result of an eight-lane vote is masked before the first-set-bit
test. The three index shuffles use the same winner. In the 32-lane
sampler a population count ranks each tie or output in lane order.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Lanes
open Lachesis

private theorem fold (l : List ℕ) (f : ℕ → Bool) (a : ℕ) :
    l.foldl (fun z i ↦ if f (i+1) then z + 2^(i+1) else z) a =
    a + 2 * l.foldl (fun z i ↦ if f (i+1) then z + 2^i else z) 0 := by
  suffices he : ∀ b : ℕ, l.foldl (fun z i ↦ if f (i+1) then z + 2^(i+1) else z) (a + 2*b) =
      a + 2 * l.foldl (fun z i ↦ if f (i+1) then z + 2^i else z) b by simpa using he 0
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    intro b
    rw [List.foldl_cons, List.foldl_cons]
    split
    · rw [show a + 2*b + 2^(i+1) = a + 2*(b+2^i) by ring, ih]
    · exact ih b

theorem ofBits_eq (f : ℕ → Bool) (n : ℕ) : Lachesis.ofBits n f = ballot f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [ballot, ← ih, Lachesis.ofBits, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      fold, Lachesis.ofBits]
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_zero, Nat.zero_add]
    cases f 0 <;> simp [Nat.add_comm]

def vote (i : Offers) (j : ℕ) : Bool :=
  if h : j < 32 then (i ⟨j,h⟩).any (·.arg != 0) else false

theorem vote_eq (i : Offers) : voteOf .ballot i = ballot (vote i) 32 := by
  rw [← ofBits_eq, Lachesis.ofBits, voteOf]
  rw [show List.range 32 = (List.finRange 32).map Fin.val by decide, List.foldl_map]
  suffices he : ∀ (l : List (Fin 32)) (a : ℕ),
      (l.filter fun k ↦ (i k).any (·.arg != 0)).foldl (fun z k ↦ z+2^k.val) a =
      l.foldl (fun z k ↦ if vote i k.val then z+2^k.val else z) a from he _ _
  intro l
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons k l ih =>
    intro a
    rw [List.filter_cons, List.foldl_cons, vote, dite_eq_left k.isLt]
    split <;> exact ih _

def mask (g : ℕ) := (2^8 - 1) <<< g

theorem mask_bit (g i : ℕ) : (mask g).testBit i = decide (g ≤ i ∧ i < g+8) := by
  rw [mask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- Restrict the whole-warp vote to a single group, in its original bit positions. -/
theorem masked_vote (i : Offers) (f : ℕ → Bool) {g : ℕ} (hg : g+8 ≤ 32)
    (h : ∀ j < 8, vote i (g+j) = f j) :
    voteOf .ballot i &&& mask g = ballot f 8 <<< g := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, vote_eq, mask_bit, Nat.testBit_shiftLeft]
  by_cases hj : g ≤ j ∧ j < g+8
  · have ht : vote i j = f (j-g) := by
      rw [← h (j-g) (by omega), Nat.add_sub_of_le hj.1]
    rw [ballot_bit _ _ _ (show j < 32 by omega), ht, decide_eq_true hj, Bool.and_true,
      decide_eq_true hj.1, Bool.true_and, ballot_bit f 8 _ (by omega : j-g < 8)]
  · rw [decide_eq_false hj, Bool.and_false]
    by_cases hl : g ≤ j
    · have hlt : ballot f 8 < 2^(j-g) :=
        (ballot_bound f 8).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
    · rw [decide_eq_false hl, Bool.false_and]

/-- On a nonzero mask `__ffs(votes) - 1` compiles to bit reversal and
`bfind.shiftamt.u32`. -/
def index (v : ℕ) : ℕ :=
  (AluOp.bfind 32 false true).apply [(AluOp.brev 32).apply [v]]

private theorem find_set {v j : ℕ} (hj : j < 32) (hit : v.testBit j = true)
    (low : ∀ i < j, v.testBit i = false) :
    (List.range 32).find? v.testBit = some j := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨hit, List.range j, (List.range (32-(j+1))).map (fun x ↦ j+1+x), ?_, ?_⟩
  · exact calc
      List.range 32 = List.range ((j+1)+(32-(j+1))) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [List.range_add, List.range_succ, List.append_assoc]; rfl
  · intro i hi
    rw [low _ (List.mem_range.mp hi)]
    rfl

theorem index_eq {v j : ℕ} (hj : j < 32) (hit : v.testBit j = true)
    (low : ∀ i < j, v.testBit i = false) : index v = j := by
  let f := fun i : ℕ ↦ v.testBit (31-i)
  have e : msb? 32 (Lachesis.ofBits 32 f) = some (31-j) := by
    rw [msb?, ofBits_eq, show (List.range 32).reverse = (List.range 32).map (31-·) by decide,
      List.find?_map]
    have he : (List.range 32).find? ((ballot f 32).testBit ∘ (31-·)) =
        (List.range 32).find? v.testBit := by
      refine List.find?_congr fun i hi ↦ ?_
      have := List.mem_range.mp hi
      rw [Function.comp_apply, ballot_bit _ _ _ (by omega)]
      unfold f
      rw [show 31-(31-i) = i by omega]
    rw [he, find_set hj hit low]
    rfl
  change (match msb? 32 (Lachesis.ofBits 32 f) with
    | some i => 31-i
    | none => 2^32-1) = _
  rw [e]
  exact Nat.sub_sub_self (show j ≤ 31 by omega)

theorem selected {g : ℕ} (hg : g+8 ≤ 32) (v : ℕ) (hv : v < 2^8) :
    (if v <<< g = 0 then 8 else index (v <<< g) - g) = first v 8 := by
  obtain ⟨hl,hn,hh⟩ := first_spec v 8
  by_cases h : first v 8 < 8
  · have hit : (v <<< g).testBit (g + first v 8) = true := by
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, hh h,
        decide_eq_true (Nat.le_add_right _ _)]
      rfl
    have hz : v <<< g ≠ 0 := by
      intro he
      simp [he] at hit
    rw [ite_eq_right hz, index_eq (by omega) hit, Nat.add_sub_cancel_left]
    intro i hi
    rw [Nat.testBit_shiftLeft]
    by_cases hi' : g ≤ i
    · rw [hn _ (by omega), Bool.and_false]
    · rw [decide_eq_false hi', Bool.false_and]
  · have he : v = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < 8
      · exact hn _ (by omega)
      · exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hf : first v 8 = 8 := by omega
    rw [hf, he, Nat.zero_shiftLeft, ite_eq_left rfl]

/-- The PTX index shuffle with control 0x181f broadcasts from the same
eight-lane group. This applies to both halves of a value and both flags. -/
theorem broadcast (g : Fin 4) (i j : Fin 8) :
    shflSrc .idx (g.val*8+i.val) j.val 6175 = (g.val*8+j.val, true) := by decide +revert

theorem winner_ptx (i : Offers) (c : Cursor) {ε : ENNReal} {m : ℕ} {trial : PMF (Option ℤ)}
    (slot : SigabaNeo.Lattices.Trapdoor.MP12.Stream.Slot ε m trial)
    {g : ℕ} (hg : g+8 ≤ 32) (h : ∀ j < 8, vote i (g+j) = active (probe c slot j)) :
    let v := voteOf .ballot i &&& mask g
    (if v = 0 then 8 else index v - g) = winner c slot := by
  dsimp only
  rw [masked_vote i _ hg h]
  exact selected hg _ (ballot_bound _ _)

/-- The rank assigned to a tie or an acceptance counts exactly the
earlier lanes. Taking all 32 lanes gives the cursor increment. -/
def rank (i : Offers) (j : ℕ) :=
  (AluOp.popc 32).apply [voteOf .ballot i &&& (2^j-1)]

theorem rank_eq (i : Offers) {j : ℕ} (hj : j ≤ 32) :
    rank i j = ((List.range j).filter (vote i)).length := by
  let f := (voteOf .ballot i &&& (2^j-1)).testBit
  change ((List.range 32).filter f).length = _
  have e : (List.range 32).filter f = (List.range j).filter (vote i) := by
    have hr : List.range 32 = List.range j ++ (List.range (32-j)).map (fun k ↦ j+k) := by
      rw [← List.range_add, Nat.add_sub_of_le hj]
    have h0 : ((List.range (32-j)).map (fun k ↦ j+k)).filter f = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      unfold f
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega : ¬j+a < j),
        Bool.and_false]
      decide
    rw [hr, List.filter_append, h0, List.append_nil]
    refine List.filter_congr fun a ha ↦ ?_
    have h := List.mem_range.mp ha
    unfold f
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true h, Bool.and_true,
      vote_eq, ballot_bit _ _ _ (h.trans_le hj)]
  rw [e]

theorem rank_next (i : Offers) {j : ℕ} (hj : j < 32) :
    rank i (j+1) = rank i j + (vote i j).toNat := by
  rw [rank_eq i hj, rank_eq i hj.le, List.range_succ, List.filter_append, List.length_append]
  cases h : vote i j <;> simp [h]

theorem rank_mono (i : Offers) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 32) :
    rank i a ≤ rank i b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [rank_next i hb]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Two writing lanes always get distinct destinations. Each position
lies before the next reserve cursor, including on the last ballot. -/
theorem rank_strict (i : Offers) {a b : ℕ} (ha : vote i a = true)
    (hab : a < b) (hb : b ≤ 32) : rank i a < rank i b := by
  refine lt_of_lt_of_le ?_ (rank_mono i hab hb)
  rw [rank_next i (by omega), ha]
  exact Nat.lt_succ_self _

theorem total (i : Offers) :
    (AluOp.popc 32).apply [voteOf .ballot i] = rank i 32 := by
  rw [rank, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rw [vote_eq]; exact ballot_bound _ _)]

end SigabaNeo.Lattices.GPU.Trapdoor.Lanes
