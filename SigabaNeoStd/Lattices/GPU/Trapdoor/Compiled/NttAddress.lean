import SigabaNeoStd.GPU.PTX.Block.Eval
import SigabaNeoStd.GPU.PTX.Block.View
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Ownership

/-!
# Register addressing inside the radix-4 passes of both transform kernels

The forward and the inverse kernel compute the base of a group, the shared
addresses of its four positions and the staged twiddle indices with the same
32-bit instructions in the same operand order. The definitions below are the
words that the symbolic evaluator `PtxSym.Block.eval` produces for them, and
the theorems identify them with the source expressions of `Transform.Ownership`.

Forward kernel, program counters and registers (`s` is `log_stride`):

* 345..348 `r290 = baseWord r286 r269 r251 r272`
* 349..350 `r292 = slotWord r88 r290`
* 351, 354 `r293 = laneWord r274 r290`, `r296 = laneWord r276 r290`
* 352..358 `r295, r298, r300 = slotWord r292 r274, r276, r278`
* 359..360, 386..387 `r302, r329 = twiddleWord r290, r293 r280 r281`
* 413..414, 438..439 `r356, r381 = twiddleWord r290, r296 r284 r285`
* 371..376 and the three later copies `tableWord r88 twiddle r8`, `r31`

Inverse kernel: 216..219 `r185 = baseWord r164 r147 r165 r181`, 220..229 the
slots `r187, r190, r193, r195` and the lanes `r188, r191`, 230..231 and 257..258
`twiddleWord r185, r191 r173 r171`, 284..285 and 309..310
`twiddleWord r185, r188 r170 r168`, with the tables at `r8` and `r32`.

The constants are taken at their intended values: the shifts `s` and `s + 2`,
the masks `2 ^ s - 1`, `2 ^ (s + 1) - 1` and `2 ^ (s + 2) - 1`, the strides
`k * 2 ^ s`, the twiddle shifts `10 - (s + 1)` and `10 - (s + 2)`, the shared
origin 1024 and the table slots 1024 and 1536.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

/-! ## Words of the symbolic evaluator -/

/-- `shr`, `shl`, `and`, `or`: the base of group `g`. -/
def baseWord (g shift wide mask : UInt64) : UInt64 :=
  low32 (shl32 (shrw 32 g shift) wide ||| low32 (g &&& mask))

/-- `add [stride, base]`: the position of a lane. -/
def laneWord (stride base : UInt64) : UInt64 := low32 (stride + base)

/-- `shl [index, 2]` and `add [origin, _]`: a 32-bit shared address. -/
def slotWord (origin index : UInt64) : UInt64 := low32 (origin + shl32 index 2)

/-- `and [position, mask]` and `shl [_, shift]`: a staged twiddle index. -/
def twiddleWord (position mask shift : UInt64) : UInt64 :=
  shl32 (low32 (position &&& mask)) shift

/-- `add [twiddle, table]`, `shl [_, 2]`, `add [origin, _]`: the shared address
of a staged word. -/
def tableWord (origin twiddle table : UInt64) : UInt64 :=
  slotWord origin (low32 (twiddle + table))

/-! ## The 32-bit operations on small numbers -/

theorem shr_u {x s : ℕ} (hx : x < 2 ^ 32) (hs : s ≤ 32) :
    shrw 32 (u x) (u s) = u (x >>> s) := by
  rw [shrw, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega), show s.min 32 = s from Nat.min_eq_left hs]

theorem shl_u {x s : ℕ} (hs : s ≤ 32) (h : x <<< s < 2 ^ 32) :
    shl32 (u x) (u s) = u (x <<< s) := by
  have hx : x ≤ x <<< s := by
    rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right x (Nat.two_pow_pos s)
  rw [shl32, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), show s.min 32 = s from Nat.min_eq_left hs,
    Nat.mod_eq_of_lt h]

theorem and_u {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 64) :
    low32 (u x &&& u y) = u (x &&& y) := by
  have h : x &&& y ≤ x := Nat.and_le_left
  rw [low32, UInt64.toNat_and, toNat_ofNat_lt (by omega), toNat_ofNat_lt hy,
    Nat.mod_eq_of_lt (by omega)]

theorem or_u {x y : ℕ} (h : x ||| y < 2 ^ 32) : low32 (u x ||| u y) = u (x ||| y) := by
  have hx : x ≤ x ||| y := Nat.left_le_or
  have hy : y ≤ x ||| y := Nat.right_le_or
  rw [low32, UInt64.toNat_or, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt h]

theorem add_u {x y : ℕ} (h : x + y < 2 ^ 32) : low32 (u x + u y) = u (x + y) := by
  rw [← UInt64.ofNat_add, low32_ofNat h]

/-! ## Generic forms -/

theorem slotWord_eq {a i : ℕ} (h : a + 4 * i < 2 ^ 32) :
    slotWord (u a) (u i) = u (a + 4 * i) := by
  have e : i <<< 2 = 4 * i := by rw [Nat.shiftLeft_eq]; omega
  rw [slotWord, show (2 : UInt64) = u 2 from rfl, shl_u (by omega) (by omega), e, add_u h]

theorem tableWord_eq {a t b : ℕ} (h : a + 4 * (b + t) < 2 ^ 32) :
    tableWord (u a) (u t) (u b) = u (a + 4 * (b + t)) := by
  rw [tableWord, add_u (by omega), Nat.add_comm t b, slotWord_eq h]

/-! ## Base and positions -/

section pass

variable {s g k : ℕ}

private theorem pass_le (hs : Ownership.Pass s) : s ≤ 8 := by
  unfold Ownership.Pass at hs; omega

/-- PCs 345..348 of the forward kernel and 216..219 of the inverse one. -/
theorem baseWord_eq (hs : Ownership.Pass s) (hg : g < 256) :
    baseWord (u g) (u s) (u (s + 2)) (u (2 ^ s - 1)) = u (Ownership.base s g) := by
  have h8 := pass_le hs
  have hb := Ownership.base_lt hs hg
  have hm : 2 ^ s - 1 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hl : (g >>> s) <<< (s + 2) ≤ Ownership.base s g := Nat.left_le_or
  have e : Ownership.base s g = (g >>> s) <<< (s + 2) ||| (g &&& (2 ^ s - 1)) := by
    rw [Ownership.base, Ownership.stride_eq]
  rw [baseWord, shr_u (by omega) (by omega), shl_u (by omega) (by omega),
    and_u (by omega) hm, or_u (by omega), e]

/-- PCs 351 and 354 of the forward kernel, 222 and 225 of the inverse one. -/
theorem laneWord_eq (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) :
    laneWord (u (k * 2 ^ s)) (u (Ownership.base s g)) = u (Ownership.position s g k) := by
  have hp := Ownership.position_lt hs hg hk
  rw [Ownership.position, Ownership.stride_eq] at hp
  rw [laneWord, add_u (by omega), Ownership.position, Ownership.stride_eq, Nat.add_comm]

/-- PCs 349..350 of the forward kernel and 220..221 of the inverse one. -/
theorem slotWord_base (hs : Ownership.Pass s) (hg : g < 256) :
    slotWord (u 1024) (u (Ownership.base s g)) =
      u (1024 + 4 * Ownership.position s g 0) := by
  have hb := Ownership.base_lt hs hg
  rw [slotWord_eq (by omega), Ownership.position, Nat.zero_mul, Nat.add_zero]

/-- PCs 352..358 of the forward kernel and 223..229 of the inverse one: the
address of lane `k` from the address of lane 0 and the stride word. -/
theorem slotWord_lane (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) :
    slotWord (u (1024 + 4 * Ownership.position s g 0)) (u (k * 2 ^ s)) =
      u (1024 + 4 * Ownership.position s g k) := by
  have hp := Ownership.position_lt hs hg hk
  simp only [Ownership.position, Ownership.stride_eq, Nat.zero_mul, Nat.add_zero] at hp ⊢
  rw [slotWord_eq (by omega)]
  exact congrArg u (by omega)

/-- The address of lane `k` directly from the base word. -/
theorem slotWord_position (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) :
    slotWord (slotWord (u 1024) (u (Ownership.base s g))) (u (k * 2 ^ s)) =
      u (1024 + 4 * Ownership.position s g k) := by
  rw [slotWord_base hs hg, slotWord_lane hs hg hk]

end pass

/-! ## Twiddles -/

section twiddle

variable {s l g k i : ℕ}

/-- The mask and shift of half `l` applied to any position of the tile. -/
theorem twiddleWord_eq (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hi : i < 1024) :
    twiddleWord (u i) (u (2 ^ (l + 1 + s) - 1)) (u (10 - (l + 1 + s))) =
      u (Ownership.twiddle s l i) := by
  have h8 := pass_le hs
  have hn : l + 1 + s ≤ 10 := by omega
  have hm : 2 ^ (l + 1 + s) - 1 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have ht : Ownership.twiddle s l i < 1024 := by
    rw [Ownership.twiddle_eq]
    calc i % 2 ^ (l + 1 + s) * 2 ^ (10 - (l + 1 + s))
        < 2 ^ (l + 1 + s) * 2 ^ (10 - (l + 1 + s)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 1024 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
  have e : Ownership.twiddle s l i =
      (i &&& (2 ^ (l + 1 + s) - 1)) <<< (10 - (l + 1 + s)) := by
    rw [Ownership.twiddle, Ownership.offset, Ownership.logLength, Nat.one_shiftLeft]
  rw [e] at ht
  rw [twiddleWord, and_u (by omega) hm, shl_u (by omega) (by omega), e]

/-- PCs 413..414 and 438..439 of the forward kernel, 230..231 and 257..258 of
the inverse one. -/
theorem twiddleWord_zero (hs : Ownership.Pass s) (hi : i < 1024) :
    twiddleWord (u i) (u (2 ^ (s + 1) - 1)) (u (10 - (s + 1))) =
      u (Ownership.twiddle s 0 i) := by
  have h := twiddleWord_eq (l := 0) hs (Or.inl rfl) hi
  rwa [show 0 + 1 + s = s + 1 by omega] at h

/-- PCs 359..360 and 386..387 of the forward kernel, 284..285 and 309..310 of
the inverse one. -/
theorem twiddleWord_one (hs : Ownership.Pass s) (hi : i < 1024) :
    twiddleWord (u i) (u (2 ^ (s + 2) - 1)) (u (10 - (s + 2))) =
      u (Ownership.twiddle s 1 i) := by
  have h := twiddleWord_eq (l := 1) hs (Or.inr rfl) hi
  rwa [show 1 + 1 + s = s + 2 by omega] at h

/-- The twiddle of lane `k` of group `g`. -/
theorem twiddleWord_position (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hg : g < 256)
    (hk : k < 4) :
    twiddleWord (u (Ownership.position s g k)) (u (2 ^ (l + 1 + s) - 1))
        (u (10 - (l + 1 + s))) = u (Ownership.twiddle s l (Ownership.position s g k)) :=
  twiddleWord_eq hs hl (Ownership.position_lt hs hg hk)

/-- A lower lane reads inside the 512 staged words. -/
theorem twiddle_lt (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4)
    (h : Ownership.Lower l k) : Ownership.twiddle s l (Ownership.position s g k) < 512 :=
  Ownership.twiddle_lt hs hl (Ownership.lower_position hs hl hk h)

/-- The shared address of the staged twiddle, slot `1024 + twiddle`. -/
theorem tableWord_twiddle (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4)
    (h : Ownership.Lower l k) :
    tableWord (u 1024) (u (Ownership.twiddle s l (Ownership.position s g k))) (u 1024) =
      u (1024 + 4 * (1024 + Ownership.twiddle s l (Ownership.position s g k))) := by
  have ht := twiddle_lt (g := g) hs hl hk h
  exact tableWord_eq (by omega)

/-- The shared address of the staged Shoup word, slot `1536 + twiddle`. -/
theorem tableWord_shoup (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4)
    (h : Ownership.Lower l k) :
    tableWord (u 1024) (u (Ownership.twiddle s l (Ownership.position s g k))) (u 1536) =
      u (1024 + 4 * (1536 + Ownership.twiddle s l (Ownership.position s g k))) := by
  have ht := twiddle_lt (g := g) hs hl hk h
  exact tableWord_eq (by omega)

/-- The twiddle and Shoup slots of a lower lane stay inside the staged tables:
slots `[1024, 1536)` and `[1536, 2048)`. -/
theorem table_slots (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4)
    (h : Ownership.Lower l k) :
    1024 + Ownership.twiddle s l (Ownership.position s g k) < 1536 ∧
      1536 + Ownership.twiddle s l (Ownership.position s g k) < 2048 := by
  have ht := twiddle_lt (g := g) hs hl hk h
  omega

end twiddle

/-! ## The four used butterflies -/

/-- The lanes whose twiddles the kernels compute: 0 and 2 at half 0, 0 and 1 at half 1. -/
theorem lower_used :
    Ownership.Lower 0 0 ∧ Ownership.Lower 0 2 ∧ Ownership.Lower 1 0 ∧ Ownership.Lower 1 1 := by
  unfold Ownership.Lower Ownership.laneHalf; decide

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
