import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot

/-!
# Arithmetic of the compiled ballot sites

`GadgetStream::sample` masks an eight-lane vote, tests it for zero and
broadcasts the winner with three index shuffles. `white_kernel` ranks
ties and acceptances with a population count of the earlier lanes. The
statements below use the constants of `cuda/mp12.cuh`: 24 rounds, 24 tie
triples and 128 outputs per warp. The last ballot may hold more
acceptances than there are free outputs.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Lanes
open Lachesis

/-! ## Gadget votes -/

/-- The branch after `and.b32` is taken exactly when no lane of the group votes. -/
theorem gadget_empty (i : Offers) (c : Cursor) {ε : ENNReal} {m : ℕ} {trial : PMF (Option ℤ)}
    (slot : SigabaNeo.Lattices.Trapdoor.MP12.Stream.Slot ε m trial) (G : Fin 4)
    (h : ∀ j < 8, vote i (G.val*8+j) = active (probe c slot j)) :
    voteOf .ballot i &&& mask (G.val*8) = 0 ↔ winner c slot = 8 := by
  have hp := winner_ptx i c slot (show G.val*8+8 ≤ 32 by omega) h
  dsimp only at hp
  constructor
  · intro hz
    rw [← hp, ite_eq_left hz]
  · intro hw
    obtain ⟨_,hn,_⟩ := winner_spec c slot
    rw [hw] at hn
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_and, mask_bit]
    by_cases hj : G.val*8 ≤ j ∧ j < G.val*8+8
    · have hv : vote i j = false := by
        have e := h (j - G.val*8) (by omega)
        rw [Nat.add_sub_of_le hj.1] at e
        rw [e]
        exact hn _ (by omega)
      rw [vote_eq, ballot_bit _ _ _ (show j < 32 by omega), hv, Bool.false_and]
    · rw [decide_eq_false hj, Bool.and_false]

/-- On the other branch every lane of the group reads the winning lane
through `shfl.sync.idx` with control 6175. -/
theorem gadget_winner (i : Offers) (c : Cursor) {ε : ENNReal} {m : ℕ} {trial : PMF (Option ℤ)}
    (slot : SigabaNeo.Lattices.Trapdoor.MP12.Stream.Slot ε m trial) (G : Fin 4)
    (h : ∀ j < 8, vote i (G.val*8+j) = active (probe c slot j))
    (hv : voteOf .ballot i &&& mask (G.val*8) ≠ 0) :
    winner c slot < 8 ∧ ∀ l : Fin 8,
      shflSrc .idx (G.val*8+l.val)
        (index (voteOf .ballot i &&& mask (G.val*8)) - G.val*8) 6175 =
        (G.val*8 + winner c slot, true) := by
  have hp := winner_ptx i c slot (show G.val*8+8 ≤ 32 by omega) h
  dsimp only at hp
  rw [ite_eq_right hv] at hp
  have hw : winner c slot < 8 :=
    lt_of_le_of_ne (winner_spec c slot).1 (mt (gadget_empty i c slot G h).mpr hv)
  refine ⟨hw, fun l ↦ ?_⟩
  rw [hp]
  exact broadcast G l ⟨_, hw⟩

/-! ## Ranks within one ballot -/

theorem rank_lt_total (i : Offers) {a : ℕ} (ha : vote i a = true) (hl : a < 32) :
    rank i a < (AluOp.popc 32).apply [voteOf .ballot i] := by
  rw [total]
  exact rank_strict i ha hl le_rfl

theorem rank_inj (i : Offers) {a b : ℕ} (ha : vote i a = true) (hb : vote i b = true)
    (hla : a < 32) (hlb : b < 32) (h : rank i a = rank i b) : a = b := by
  rcases lt_trichotomy a b with hl | he | hl
  · exact absurd h (rank_strict i ha hl hlb.le).ne
  · exact he
  · exact absurd h (rank_strict i hb hl hla.le).ne'

/-- Every rank below the population count belongs to a voting lane. -/
theorem rank_hit (i : Offers) {r b : ℕ} (hb : b ≤ 32) (hr : r < rank i b) :
    ∃ a < b, vote i a = true ∧ rank i a = r := by
  induction b with
  | zero =>
    rw [rank_eq i hb] at hr
    exact absurd hr (by simp)
  | succ b ih =>
    by_cases hlt : r < rank i b
    · obtain ⟨a,ha,hv⟩ := ih (by omega) hlt
      exact ⟨a, by omega, hv⟩
    · rw [rank_next i (by omega)] at hr
      cases hv : vote i b
      · rw [hv, Bool.toNat_false] at hr
        omega
      · rw [hv, Bool.toNat_true] at hr
        exact ⟨b, Nat.lt_succ_self _, hv, by omega⟩

/-! ## Tie triples of `white_kernel` -/

/-- Tape index of word `k` of tie triple `slot`. A warp owns
`pw*32*24` proposal words followed by 24 triples. -/
def tieWord (pw warp slot k : ℕ) := warp*(pw*32*24+3*24) + pw*32*24 + 3*slot + k

/-- Tape index of proposal word `e` of a lane, relative to its warp. -/
def proposalWord (pw round lane e : ℕ) := 32*pw*round + lane + 32*e

theorem proposalWord_lt {pw round lane e : ℕ} (hr : round < 24) (hl : lane < 32) (he : e < pw) :
    proposalWord pw round lane e < pw*32*24 := by
  have h : pw*round ≤ pw*23 := Nat.mul_le_mul_left _ (by omega)
  rw [proposalWord, Nat.mul_assoc]
  omega

/-- After the check `used + __popc(tied) <= tie_slots`, a tied lane
reads three words that end before the triples of the next round and
before the tape of the next warp. -/
theorem tie_words (i : Offers) (pw warp : ℕ) {used a k : ℕ} (ha : vote i a = true) (hl : a < 32)
    (hfit : used + (AluOp.popc 32).apply [voteOf .ballot i] ≤ 24) (hk : k < 3) :
    used + rank i a < 24 ∧
    tieWord pw warp (used + rank i a) k <
      tieWord pw warp (used + (AluOp.popc 32).apply [voteOf .ballot i]) 0 ∧
    tieWord pw warp (used + (AluOp.popc 32).apply [voteOf .ballot i]) 0 ≤
      (warp+1)*(pw*32*24+3*24) := by
  have h := rank_lt_total i ha hl
  simp only [tieWord, Nat.succ_mul]
  omega

/-- A later lane of the same ballot starts after the whole triple of an earlier tied lane. -/
theorem tie_words_next (i : Offers) (pw warp used : ℕ) {a b k : ℕ} (ha : vote i a = true)
    (hab : a < b) (hb : b ≤ 32) (hk : k < 3) :
    tieWord pw warp (used + rank i a) k < tieWord pw warp (used + rank i b) 0 := by
  have h := rank_strict i ha hab hb
  simp only [tieWord]
  omega

/-- Distinct warps, triples or words give distinct tape indices. -/
theorem tieWord_inj {pw w w' s s' k k' : ℕ} (hs : s < 24) (hs' : s' < 24) (hk : k < 3)
    (hk' : k' < 3) (h : tieWord pw w s k = tieWord pw w' s' k') : w = w' ∧ s = s' ∧ k = k' := by
  simp only [tieWord] at h
  have hw : w = w' := by
    rcases lt_trichotomy w w' with hl | he | hl
    · have := Nat.mul_le_mul_right (pw*32*24+3*24) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right (pw*32*24+3*24) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
  subst hw
  omega

/-- The triples of a warp lie after all of its proposal words. -/
theorem proposal_lt_tie {pw warp round lane e : ℕ} (hr : round < 24) (hl : lane < 32)
    (he : e < pw) (slot k : ℕ) :
    warp*(pw*32*24+3*24) + proposalWord pw round lane e < tieWord pw warp slot k := by
  have h := proposalWord_lt hr hl he
  simp only [tieWord]
  omega

/-! ## Output compaction of `white_kernel` -/

/-- A lane that passes `at < white_per_warp` writes below both the new
count and the warp limit. -/
theorem write_bound (i : Offers) (warp : ℕ) {count a : ℕ} (ha : vote i a = true) (hl : a < 32)
    (hat : count + rank i a < 128) :
    count + rank i a < min (count + (AluOp.popc 32).apply [voteOf .ballot i]) 128 ∧
    warp*128 + (count + rank i a) < (warp+1)*128 := by
  have h := rank_lt_total i ha hl
  omega

/-- On a partial last ballot the lanes that still write form a prefix of the accepting lanes. -/
theorem write_prefix (i : Offers) {count a b : ℕ} (ha : vote i a = true) (hab : a < b)
    (hb : b ≤ 32) (hat : count + rank i b < 128) : count + rank i a < 128 :=
  (Nat.add_lt_add_left (rank_strict i ha hab hb) count).trans hat

/-- Each emitted position has exactly one writer. -/
theorem write_cover (i : Offers) {count p : ℕ} (hc : count ≤ p)
    (hp : p < count + (AluOp.popc 32).apply [voteOf .ballot i]) :
    ∃ a < 32, vote i a = true ∧ count + rank i a = p ∧
      ∀ b < 32, vote i b = true → count + rank i b = p → b = a := by
  rw [total] at hp
  obtain ⟨a,ha,hv,hr⟩ := rank_hit i le_rfl (show p - count < rank i 32 by omega)
  refine ⟨a, ha, hv, by omega, fun b hb hvb he ↦ ?_⟩
  exact rank_inj i hvb hv hb ha (by omega)

theorem output_inj {w w' p p' : ℕ} (hp : p < 128) (hp' : p' < 128)
    (h : w*128 + p = w'*128 + p') : w = w' ∧ p = p' := by
  omega

/-- A started warp writes inside the proposal array. -/
theorem output_lt {warp p n : ℕ} (hd : 128 ∣ n) (hw : warp*128 < n) (hp : p < 128) :
    warp*128 + p < n := by
  obtain ⟨q,rfl⟩ := hd
  omega

/-- The zero fill `i = count + lane; i += 32` visits each remaining position once. -/
theorem fill_inj {count l l' t t' : ℕ} (hl : l < 32) (hl' : l' < 32)
    (h : count + l + 32*t = count + l' + 32*t') : l = l' ∧ t = t' := by
  omega

theorem fill_cover {count p : ℕ} (hc : count ≤ p) : ∃ l < 32, ∃ t, count + l + 32*t = p :=
  ⟨(p-count) % 32, Nat.mod_lt _ (by decide), (p-count) / 32, by omega⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Lanes
