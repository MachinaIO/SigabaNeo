import Mathlib.Logic.Equiv.Defs

/-!
# Ownership and indexing of the 1024-point radix-4 transform

`ntt` in `cuda/operations.cuh` launches `raw_ntt_blocked_kernel<Forward, 4, uint32_t>`
with one block of 256 threads on a single tile of 1024 coefficients. The kernel runs
five calls of `raw_ntt_blocked_pass<Forward, 4>` in `cuda/transforms.cuh`. Their strides are
256, 64, 16, 4, 1 in the forward transform and 1, 4, 16, 64, 256 in the inverse one.
The block has `tile / 4` threads, so the group of a thread is its thread index.

This file models the shift and mask expressions of that source on natural numbers.
Every modeled value is below 1024, so 32-bit arithmetic does not wrap. It proves
that the groups partition the tile, that a pass of stride at most 32 keeps every
warp inside its own chunk of 128 coefficients, that the staged twiddle indices are
in range and that the in-register butterflies are the scalar stage butterflies.
The statements concern the source text only, not the compiled code.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Ownership

/-! ## Source expressions -/

/-- `stride = 1U << log_stride`. -/
def stride (s : Nat) : Nat := 1 <<< s

/-- The five values of `log_stride` of the radix-4 passes on a 1024-point tile. -/
def Pass (s : Nat) : Prop := s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8

/-- A pass that the kernel marks `local`: full radix and `log_stride <= 5`. -/
def Local (s : Nat) : Prop := s = 0 ∨ s = 2 ∨ s = 4

/-- `base = ((group >> log_stride) << (log_stride + log_rp)) | (group & (stride - 1))`
with `log_rp = 2`. -/
def base (s g : Nat) : Nat := ((g >>> s) <<< (s + 2)) ||| (g &&& (stride s - 1))

/-- `base + k * stride`, the position of lane `k` of group `g`. -/
def position (s g k : Nat) : Nat := base s g + k * stride s

/-- `half = 1U << log_half`, the lane distance of a butterfly inside a group. -/
def laneHalf (l : Nat) : Nat := 1 <<< l

/-- The lanes the inner loop keeps: it skips `k` when `k & half` is nonzero. -/
def Lower (l k : Nat) : Prop := k &&& laneHalf l = 0

/-- `log_length = log_half + 1 + log_stride`. -/
def logLength (s l : Nat) : Nat := l + 1 + s

/-- `offset = (base + k * stride) & ((1U << log_length) - 1)` at position `i`. -/
def offset (s l i : Nat) : Nat := i &&& ((1 <<< logLength s l) - 1)

/-- `twiddle = offset << (log_tile - log_length)` with `log_tile = 10`. -/
def twiddle (s l i : Nat) : Nat := offset s l i <<< (10 - logLength s l)

/-- The staging loop reads `twiddles[index << (log_n - log_tile + 1)]`
with `log_n = log_tile = 10`. -/
def staged (index : Nat) : Nat := index <<< (10 - 10 + 1)

/-- `index = threadIdx.x + k * blockDim.x` in the staging, load and store loops. -/
def blockIndex (t k : Nat) : Nat := t + k * 256

/-- The scalar distance between the two positions of a butterfly. -/
def half (s l : Nat) : Nat := stride s * 2 ^ l

/-- The group that owns position `i`. -/
def group (s i : Nat) : Nat := i / 2 ^ (s + 2) * 2 ^ s + i % 2 ^ s

/-- The lane of position `i` inside its group. -/
def lane (s i : Nat) : Nat := i / 2 ^ s % 4

/-! ## Arithmetic forms -/

theorem stride_eq (s : Nat) : stride s = 2 ^ s := by
  simp [stride, Nat.shiftLeft_eq]

theorem base_eq (s g : Nat) : base s g = g / 2 ^ s * 2 ^ (s + 2) + g % 2 ^ s := by
  have h : g % 2 ^ s < 2 ^ (s + 2) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos s))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [base, stride_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem position_eq (s g k : Nat) :
    position s g k = g / 2 ^ s * 2 ^ (s + 2) + g % 2 ^ s + k * 2 ^ s := by
  rw [position, base_eq, stride_eq]

theorem offset_eq (s l i : Nat) : offset s l i = i % 2 ^ (l + 1 + s) := by
  rw [offset, logLength, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem twiddle_eq (s l i : Nat) :
    twiddle s l i = i % 2 ^ (l + 1 + s) * 2 ^ (10 - (l + 1 + s)) := by
  rw [twiddle, offset_eq, logLength, Nat.shiftLeft_eq]

theorem staged_eq (index : Nat) : staged index = 2 * index := by
  simp [staged, Nat.shiftLeft_eq, Nat.mul_comm]

theorem half_eq (s l : Nat) : half s l = 2 ^ s * 2 ^ l := by
  rw [half, stride_eq]

theorem Local.pass {s : Nat} (h : Local s) : Pass s := by
  unfold Local at h; unfold Pass; omega

theorem local_iff {s : Nat} (h : Pass s) : Local s ↔ s ≤ 5 := by
  unfold Pass at h; unfold Local; omega

/-- The lower-lane test of the source is the scalar parity test on the lane. -/
theorem lower_iff {l k : Nat} (hl : l = 0 ∨ l = 1) (hk : k < 4) :
    Lower l k ↔ k / 2 ^ l % 2 = 0 := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  unfold Lower laneHalf
  rcases hl with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl <;> decide

/-- At `log_half = 0` the two butterflies start at lanes 0 and 2,
at `log_half = 1` at lanes 0 and 1. -/
theorem lower_lanes {l k : Nat} (hl : l = 0 ∨ l = 1) (hk : k < 4) :
    Lower l k ↔ (l = 0 ∧ (k = 0 ∨ k = 2)) ∨ (l = 1 ∧ (k = 0 ∨ k = 1)) := by
  rw [lower_iff hl hk]
  rcases hl with rfl | rfl <;> simp <;> omega

/-! ## Bounds and the partition of the tile -/

theorem base_lt {s g : Nat} (hs : Pass s) (hg : g < 256) :
    base s g + 3 * stride s < 1024 := by
  rw [base_eq, stride_eq]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem position_lt {s g k : Nat} (hs : Pass s) (hg : g < 256) (hk : k < 4) :
    position s g k < 1024 := by
  rw [position_eq]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem group_lt {s i : Nat} (hs : Pass s) (hi : i < 1024) : group s i < 256 := by
  unfold group
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem lane_lt (s i : Nat) : lane s i < 4 := Nat.mod_lt _ (by decide)

theorem group_position {s g k : Nat} (hs : Pass s) (hk : k < 4) :
    group s (position s g k) = g := by
  rw [position_eq]; unfold group
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem lane_position {s g k : Nat} (hs : Pass s) (hk : k < 4) :
    lane s (position s g k) = k := by
  rw [position_eq]; unfold lane
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem position_group_lane {s : Nat} (hs : Pass s) (i : Nat) :
    position s (group s i) (lane s i) = i := by
  rw [position_eq]; unfold group lane
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Two threads never touch the same position in one pass, and neither do two lanes. -/
theorem position_injective {s g k g' k' : Nat} (hs : Pass s) (hk : k < 4) (hk' : k' < 4)
    (h : position s g k = position s g' k') : g = g' ∧ k = k' := by
  constructor
  · rw [← group_position (g := g) hs hk, h, group_position hs hk']
  · rw [← lane_position (g := g) hs hk, h, lane_position hs hk']

/-- Each pass assigns the 1024 positions to the 256 threads, four lanes each. -/
def owner {s : Nat} (hs : Pass s) : Fin 256 × Fin 4 ≃ Fin 1024 where
  toFun x := ⟨position s x.1 x.2, position_lt hs x.1.isLt x.2.isLt⟩
  invFun i := (⟨group s i, group_lt hs i.isLt⟩, ⟨lane s i, lane_lt s i⟩)
  left_inv x := by
    ext
    · exact group_position hs x.2.isLt
    · exact lane_position hs x.2.isLt
  right_inv i := Fin.ext (position_group_lane hs i)

@[simp] theorem owner_apply {s : Nat} (hs : Pass s) (x : Fin 256 × Fin 4) :
    (owner hs x : Nat) = position s x.1 x.2 := rfl

/-! ## Staging, load and store loops -/

/-- The staging loop with `k < 2` writes inside the 512 staged twiddles. -/
theorem blockIndex_lt_staged {t k : Nat} (ht : t < 256) (hk : k < 2) :
    blockIndex t k < 512 := by
  unfold blockIndex; omega

/-- Every staged twiddle is written, by exactly one thread and iteration. -/
theorem blockIndex_staged {i : Nat} (hi : i < 512) :
    i % 256 < 256 ∧ i / 256 < 2 ∧ blockIndex (i % 256) (i / 256) = i := by
  unfold blockIndex; omega

/-- The load and store loops with `k < 4` stay inside the tile. -/
theorem blockIndex_lt {t k : Nat} (ht : t < 256) (hk : k < 4) : blockIndex t k < 1024 := by
  unfold blockIndex; omega

theorem blockIndex_cover {i : Nat} (hi : i < 1024) :
    i % 256 < 256 ∧ i / 256 < 4 ∧ blockIndex (i % 256) (i / 256) = i := by
  unfold blockIndex; omega

theorem blockIndex_injective {t k t' k' : Nat} (ht : t < 256) (ht' : t' < 256)
    (h : blockIndex t k = blockIndex t' k') : t = t' ∧ k = k' := by
  unfold blockIndex at h; omega

/-- The staging loop reads inside the 1024 global powers. -/
theorem staged_lt {index : Nat} (h : index < 512) : staged index < 1024 := by
  rw [staged_eq]; omega

/-! ## Butterflies of a group are the scalar stage butterflies -/

section stage

variable {s l g k : Nat}

/-- The partner lane of a lower lane is one of the four registers. -/
theorem partner_lt (hl : l = 0 ∨ l = 1) (hk : k < 4) (h : Lower l k) :
    k + laneHalf l < 4 := by
  rw [lower_iff hl hk] at h
  unfold laneHalf
  rcases hl with rfl | rfl <;> simp at h ⊢ <;> omega

/-- The partner lane is the other lane of the same pair. -/
theorem partner_not_lower (hl : l = 0 ∨ l = 1) (hk : k < 4) (h : Lower l k) :
    ¬ Lower l (k + laneHalf l) := by
  have hp := partner_lt hl hk h
  rw [lower_iff hl hk] at h
  rw [lower_iff hl hp]
  unfold laneHalf
  rcases hl with rfl | rfl <;> simp at h ⊢ <;> omega

/-- Register `k + half` holds the scalar upper partner `i + half`. -/
theorem position_partner (s g k l : Nat) :
    position s g (k + laneHalf l) = position s g k + half s l := by
  simp only [position, half, laneHalf, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_mul,
    Nat.add_assoc, Nat.mul_comm]

/-- A lower lane is a lower position of the scalar stage of length `2 * half`. -/
theorem lower_position (hs : Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4)
    (h : Lower l k) : position s g k / half s l % 2 = 0 := by
  rw [lower_iff hl hk] at h
  rw [position_eq, half_eq]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp at h ⊢ <;> omega

/-- Conversely, the lane of a lower scalar position is a lower lane, so the
butterflies of all groups are exactly the butterflies of the scalar stage. -/
theorem lower_lane (hs : Pass s) (hl : l = 0 ∨ l = 1) {i : Nat}
    (h : i / half s l % 2 = 0) : Lower l (lane s i) := by
  rw [lower_iff hl (lane_lt s i)]
  rw [half_eq] at h
  unfold lane
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp at h ⊢ <;> omega

/-- Both positions of a butterfly lie in the same scalar block of length `2 * half`. -/
theorem partner_block (hs : Pass s) (hl : l = 0 ∨ l = 1) {i : Nat}
    (h : i / half s l % 2 = 0) :
    (i + half s l) / (2 * half s l) = i / (2 * half s l) ∧
      (i + half s l) / half s l % 2 = 1 ∧
      (i + half s l) % half s l = i % half s l := by
  rw [half_eq] at h ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp at h ⊢ <;> omega

/-- The staged index of a lower position is its offset in the scalar block
times `1024 / (2 * half)`. -/
theorem twiddle_lower (hs : Pass s) (hl : l = 0 ∨ l = 1) {i : Nat}
    (h : i / half s l % 2 = 0) :
    twiddle s l i = i % half s l * (1024 / (2 * half s l)) := by
  rw [half_eq] at h ⊢
  rw [twiddle_eq]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp at h ⊢ <;> omega

/-- The pass reads inside the 512 staged twiddles and Shoup constants. -/
theorem twiddle_lt (hs : Pass s) (hl : l = 0 ∨ l = 1) {i : Nat}
    (h : i / half s l % 2 = 0) : twiddle s l i < 512 := by
  rw [half_eq] at h
  rw [twiddle_eq]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp at h ⊢ <;> omega

/-- The staged word at that index is the global power with the scalar exponent. -/
theorem staged_twiddle_lower (hs : Pass s) (hl : l = 0 ∨ l = 1) {i : Nat}
    (h : i / half s l % 2 = 0) :
    staged (twiddle s l i) = 2 * (i % half s l) * (1024 / (2 * half s l)) ∧
      staged (twiddle s l i) < 1024 := by
  have hlt := twiddle_lt hs hl h
  rw [staged_eq, twiddle_lower hs hl h, Nat.mul_assoc] at *
  exact ⟨rfl, by omega⟩

/-- The key statement for one butterfly of thread `g` at lane `k`: with
`i = base + k * stride` and `half = stride * 2 ^ log_half`, the lane is a lower
position of the scalar stage, register `k + 2 ^ log_half` holds position
`i + half`, and the staged twiddle is the global power of exponent
`2 * (i % half) * (1024 / (2 * half))`. All indices are in range. -/
theorem butterfly (hs : Pass s) (hl : l = 0 ∨ l = 1) (hg : g < 256) (hk : k < 4)
    (h : Lower l k) :
    k + laneHalf l < 4 ∧
      position s g k / half s l % 2 = 0 ∧
      position s g (k + laneHalf l) = position s g k + half s l ∧
      position s g k + half s l < 1024 ∧
      twiddle s l (position s g k) < 512 ∧
      staged (twiddle s l (position s g k)) =
        2 * (position s g k % half s l) * (1024 / (2 * half s l)) ∧
      staged (twiddle s l (position s g k)) < 1024 := by
  have hp := partner_lt hl hk h
  have hi := lower_position (g := g) hs hl hk h
  have ht := staged_twiddle_lower hs hl hi
  refine ⟨hp, hi, position_partner s g k l, ?_, twiddle_lt hs hl hi, ht.1, ht.2⟩
  rw [← position_partner]
  exact position_lt hs hg hp

end stage

/-! ## Warp ownership -/

/-- In a pass of stride at most 32 the warp of the owning thread is the index
of the 128-coefficient chunk that holds the position. -/
theorem position_chunk {s g k : Nat} (hs : Local s) (hk : k < 4) :
    position s g k / 128 = g / 32 := by
  rw [position_eq]
  rcases hs with rfl | rfl | rfl <;> simp <;> omega

theorem group_warp {s i : Nat} (hs : Local s) : group s i / 32 = i / 128 := by
  unfold group
  rcases hs with rfl | rfl | rfl <;> simp <;> omega

/-- Warp `w` owns exactly the chunk `[128 w, 128 (w + 1))`. -/
theorem position_mem_chunk {s g k : Nat} (hs : Local s) (hk : k < 4) :
    128 * (g / 32) ≤ position s g k ∧ position s g k < 128 * (g / 32 + 1) := by
  have h := position_chunk (g := g) hs hk
  omega

/-- Between two consecutive local passes, every position a thread reads or
writes was last written by a thread of its own warp. A warp barrier therefore
orders all the accesses, and no block barrier is needed. -/
theorem local_writer_warp {s s' g k : Nat} (hs : Local s) (hs' : Local s') (hk : k < 4) :
    group s (position s' g k) / 32 = g / 32 := by
  rw [group_warp hs, position_chunk hs' hk]

/-- The same statement on threads: accesses of different warps are disjoint
across two consecutive local passes. -/
theorem local_disjoint {s s' g g' k k' : Nat} (hs : Local s) (hs' : Local s')
    (hk : k < 4) (hk' : k' < 4) (h : position s g k = position s' g' k') :
    g / 32 = g' / 32 := by
  rw [← position_chunk hs hk, h, position_chunk hs' hk']

/-! ## Schedule of the kernel loop -/

/-- `bits` of the kernel loop for `R = 4`, where `log_r = 2`. -/
def bits (forward : Bool) (remaining : Nat) : Nat :=
  if forward && remaining % 2 != 0 then remaining % 2
  else if remaining < 2 then remaining else 2

/-- The `while (remaining != 0)` loop for `R = 4`. Each entry is `log_stride`
of the pass and the argument `previous_local && local` of the barrier before it.
With 256 threads the barrier is `__syncwarp` exactly when that argument is true. -/
def schedule (forward : Bool) : Nat → Nat → Nat → Bool → List (Nat × Bool)
  | 0, _, _, _ => []
  | fuel + 1, remaining, logSpan, previousLocal =>
    if remaining = 0 then [] else
      let b := bits forward remaining
      let logStride := if forward then logSpan - b else logSpan
      let isLocal := b == 2 && decide (logStride ≤ 5)
      (logStride, previousLocal && isLocal) ::
        schedule forward fuel (remaining - b)
          (if forward then logSpan - b else logSpan + b) isLocal

/-- Forward: strides 256, 64, 16, 4, 1. Only the last two passes follow a local
pass and use a warp barrier. -/
theorem schedule_forward :
    schedule true 10 10 10 false =
      [(8, false), (6, false), (4, false), (2, true), (0, true)] := by decide

/-- Inverse: strides 1, 4, 16, 64, 256. Only the second and third passes follow
a local pass and use a warp barrier. -/
theorem schedule_inverse :
    schedule false 10 10 0 false =
      [(0, false), (2, true), (4, true), (6, false), (8, false)] := by decide

/-- Every pass has one of the five modeled strides, and a warp barrier only
ever separates two local passes. -/
def Sound (passes : List (Nat × Bool)) : Prop :=
  (∀ p ∈ passes, Pass p.1) ∧
    ∀ j, (h : j + 1 < passes.length) → passes[j + 1].2 = true →
      Local passes[j].1 ∧ Local passes[j + 1].1

private theorem sound_of_five {a b c d e : Nat × Bool}
    (hp : Pass a.1 ∧ Pass b.1 ∧ Pass c.1 ∧ Pass d.1 ∧ Pass e.1)
    (h1 : b.2 = true → Local a.1 ∧ Local b.1) (h2 : c.2 = true → Local b.1 ∧ Local c.1)
    (h3 : d.2 = true → Local c.1 ∧ Local d.1) (h4 : e.2 = true → Local d.1 ∧ Local e.1) :
    Sound [a, b, c, d, e] := by
  refine ⟨by simpa using hp, fun j h ↦ ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at h; omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem schedule_forward_sound : Sound (schedule true 10 10 10 false) := by
  rw [schedule_forward]
  apply sound_of_five <;> simp [Pass, Local]

theorem schedule_inverse_sound : Sound (schedule false 10 10 0 false) := by
  rw [schedule_inverse]
  apply sound_of_five <;> simp [Pass, Local]

end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Ownership
