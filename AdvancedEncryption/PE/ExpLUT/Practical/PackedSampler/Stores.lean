import PE.ExpLUT.Practical.PackedSampler.Host
import PE.ExpLUT.Practical.PackedSampler.Queue
import PE.ExpLUT.Practical.PackedSampler.Lower

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- A fresh Store receives an append transcript of immutable tiles.
The replay model allows arbitrary uninitialized words above the cursor. -/
def appendTile {α : Type} (src : ℕ → α) (w : ℕ) (x : ℕ → α) (b : ℕ) :=
  fun i => if i/w=b then src (b*w+i%w) else x i

def appendAll {α : Type} (src : ℕ → α) (w : ℕ) (x : ℕ → α) (n : ℕ) :=
  (List.range n).foldl (appendTile src w) x

theorem append_prefix {α : Type} (src : ℕ → α) (_hw : 0<w) (x : ℕ → α) (n : ℕ) (i : ℕ) :
    appendAll src w x n i = if i/w<n then src i else x i := by
  induction n with
  | zero => simp [appendAll]
  | succ n ih =>
    rw [appendAll,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ← appendAll,appendTile,ih]
    by_cases h : i/w=n
    · subst n
      rw [Nat.div_add_mod',ite_eq_left rfl,ite_eq_left (by omega)]
    · rw [ite_eq_right h];split_ifs <;> first | rfl | omega

theorem replay_store {α : Type} (src : ℕ → α) (hw : 0<w) (x : ℕ → α)
    (h : p+i<n*w) (hi : i<m) (rp : ℕ) :
    select (backing rp (appendAll src w x n)) (loc rp p m i) = src (p+i) := by
  rw [sequential_copy _ _ _ hi,append_prefix _ hw,ite_eq_left ((Nat.div_lt_iff_lt_mul hw).2 h)]

theorem anchor_replay (rows : ℕ → ℤ) (x : ℕ → ℤ) (hr : r<256) (hi : i<W*N) (rp : ℕ) :
    select (backing rp (appendAll rows (8*W*N) x 32)) (loc rp (r*(W*N)) (W*N) i) =
      rows (r*(W*N)+i) :=
  by
    refine replay_store rows (by decide) x ?_ hi rp
    rw [store_sizes.2.2.2.2.2.2]
    have he := (anchor_cover hr hi).2.2
    unfold W N at *;omega

theorem lower_replay (ms : Master) (x : Buffer) (hb : b<128)
    (hi : i<tile*triangle) (rp : ℕ) :
    select (backing rp (appendAll (packed ms) (tile*triangle) x 128))
      (loc rp (b*(tile*triangle)) (tile*triangle) i) = packed ms (b*(tile*triangle)+i) :=
  by
    refine replay_store (packed ms) (by decide) x ?_ hi rp
    rw [store_sizes.2.2.2.2.2.1]
    exact (tile_cover hb hi).2.1

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
