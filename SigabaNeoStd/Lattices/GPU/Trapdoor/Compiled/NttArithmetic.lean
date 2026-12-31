import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Butterflies
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bits

/-!
# Word arithmetic of the compiled transform kernels

The decoded `ntt_forward_kernel` and `ntt_inverse_kernel` inline `raw_ntt_add`,
`raw_ntt_sub` and `raw_ntt_mul` as short runs of 32-bit instructions. The definitions
below are the expressions that the symbolic evaluator `PtxSym.Block.eval` returns for
those runs, in the operand order of the listings. The `_run` theorems check this by
evaluation. The remaining theorems identify the expressions with the word arithmetic of
`Transform.Words` and with the table operations of `Transform.Butterflies`.

| run | forward | inverse |
| --- | --- | --- |
| `plus` | 363..366 | 326..329 |
| `minus` | 367..370 | |
| `minusRev` | | 330..333 |
| `times` | 378, 380..385 | |
| `timesRev` | | 318, 320..325 |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX

/-! ## The expressions -/

/-- The flag of `setp.lt.u32`. -/
def less (x y : UInt64) : UInt64 := if x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32 then 1 else 0

/-- `setp.lt.u32`, `selp 0, p` and `sub.s32`: one conditional subtraction of `p`. -/
def reduce (r p : UInt64) : UInt64 := low32 (r - if less r p = 0 then p else u 0)

/-- `raw_ntt_add`: the wrapping sum and its conditional subtraction. -/
def plus (a b p : UInt64) : UInt64 := reduce (low32 (a + b)) p

/-- The correction selected by `setp.lt.u32` and `selp p, 0`. -/
def borrow (a b p : UInt64) : UInt64 := if less a b = 0 then u 0 else p

/-- `raw_ntt_sub` as compiled in the forward kernel: correction plus wrapping delta. -/
def minus (a b p : UInt64) : UInt64 := low32 (borrow a b p + low32 (a - b))

/-- `raw_ntt_sub` as compiled in the inverse kernel: wrapping delta plus correction. -/
def minusRev (a b p : UInt64) : UInt64 := low32 (low32 (a - b) + borrow a b p)

/-- The unreduced Shoup remainder from a low product `lo`. -/
def remainder (lo v sh p : UInt64) : UInt64 := low32 (lo - low32 (high32 v sh * p))

/-- `raw_ntt_mul` as compiled in the forward kernel. The low product is `v * m`, the
high product is `umulhi(v, sh)`. -/
def times (v m sh p : UInt64) : UInt64 := reduce (remainder (low32 (v * m)) v sh p) p

/-- `raw_ntt_mul` as compiled in the inverse kernel. The low product is `m * v`. -/
def timesRev (v m sh p : UInt64) : UInt64 := reduce (remainder (low32 (m * v)) v sh p) p

/-! ## The evaluator returns these expressions -/

/-- Forward 363..366 and inverse 326..329. -/
theorem plus_run (a b p : UInt64) :
    ((eval (.add 32) [a, b]).bind fun s =>
      (eval (.setp .lt 32 false) [s, p]).bind fun c =>
      (eval .selp [u 0, p, c]).bind fun d => eval (.sub 32) [s, d]) = some (plus a b p) := rfl

/-- Forward 367..370. -/
theorem minus_run (a b p : UInt64) :
    ((eval (.setp .lt 32 false) [a, b]).bind fun c =>
      (eval .selp [p, u 0, c]).bind fun d =>
      (eval (.sub 32) [a, b]).bind fun e => eval (.add 32) [d, e]) = some (minus a b p) := rfl

/-- Inverse 330..333. -/
theorem minusRev_run (a b p : UInt64) :
    ((eval (.setp .lt 32 false) [a, b]).bind fun c =>
      (eval .selp [p, u 0, c]).bind fun d =>
      (eval (.sub 32) [a, b]).bind fun e => eval (.add 32) [e, d]) = some (minusRev a b p) := rfl

/-- Forward 378 and 380..385. -/
theorem times_run (v m sh p : UInt64) :
    ((eval (.mulLo 32) [v, m]).bind fun lo =>
      (eval (.mulHi 32 false) [v, sh]).bind fun hi =>
      (eval (.mulLo 32) [hi, p]).bind fun q =>
      (eval (.sub 32) [lo, q]).bind fun r =>
      (eval (.setp .lt 32 false) [r, p]).bind fun c =>
      (eval .selp [u 0, p, c]).bind fun d => eval (.sub 32) [r, d]) =
      some (times v m sh p) := rfl

/-- Inverse 318 and 320..325. -/
theorem timesRev_run (v m sh p : UInt64) :
    ((eval (.mulLo 32) [m, v]).bind fun lo =>
      (eval (.mulHi 32 false) [v, sh]).bind fun hi =>
      (eval (.mulLo 32) [hi, p]).bind fun q =>
      (eval (.sub 32) [lo, q]).bind fun r =>
      (eval (.setp .lt 32 false) [r, p]).bind fun c =>
      (eval .selp [u 0, p, c]).bind fun d => eval (.sub 32) [r, d]) =
      some (timesRev v m sh p) := rfl

theorem minusRev_eq (a b p : UInt64) : minusRev a b p = minus a b p := by
  rw [minusRev, minus, UInt64.add_comm]

theorem timesRev_eq (v m sh p : UInt64) : timesRev v m sh p = times v m sh p := by
  rw [timesRev, times, UInt64.mul_comm]

/-! ## Values of the expressions -/

theorem less_eq_zero (x y : UInt64) :
    less x y = 0 ↔ y.toNat % 2 ^ 32 ≤ x.toNat % 2 ^ 32 := by
  unfold less
  split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem zero_toNat : (u 0).toNat = 0 := rfl

theorem reduce_toNat {r p : UInt64} (hr : r.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) :
    (reduce r p).toNat =
      if p.toNat ≤ r.toNat then (r.toNat + 2 ^ 32 - p.toNat) % 2 ^ 32 else r.toNat := by
  have e := less_eq_zero r p
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp] at e
  unfold reduce
  rw [low32_toNat, UInt64.toNat_sub]
  by_cases h : p.toNat ≤ r.toNat
  · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    omega
  · rw [ite_eq_right (fun c => h (e.mp c)), ite_eq_right h, zero_toNat]
    omega

theorem low32_lt (x : UInt64) : (low32 x).toNat < 2 ^ 32 := by
  rw [low32_toNat]
  exact Nat.mod_lt _ (by decide)

/-- The sum needs no bound on its inputs. -/
theorem plus_toNat (a b : UInt64) {p : UInt64} (hp : p.toNat < 2 ^ 32) :
    (plus a b p).toNat = Transform.addWord a.toNat b.toNat p.toNat := by
  rw [plus, reduce_toNat (low32_lt _) hp, low32_toNat, UInt64.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  rfl

/-- The modulus of the difference is used only modulo `2^32`. -/
theorem minus_toNat {a b : UInt64} (p : UInt64) (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) :
    (minus a b p).toNat = Transform.subWord a.toNat b.toNat p.toNat := by
  have e := less_eq_zero a b
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  have hp := p.toNat_lt
  unfold minus borrow Transform.subWord
  rw [low32_toNat, UInt64.toNat_add, low32_toNat, UInt64.toNat_sub]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left (e.mpr h), ite_eq_left h, zero_toNat]
    omega
  · rw [ite_eq_right (fun c => h (e.mp c)), ite_eq_right h]
    omega

theorem high32_toNat {v sh : UInt64} (hv : v.toNat < 2 ^ 32) (hs : sh.toNat < 2 ^ 32) :
    (high32 v sh).toNat = Transform.umulhi v.toNat sh.toNat := by
  have h := Transform.umulhi_eq hv hs
  have l : Transform.umulhi v.toNat sh.toNat < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [high32, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hs, ← h]
  exact Nat.mod_eq_of_lt (l.trans (by decide))

theorem remainder_toNat {v sh p : UInt64} (m : UInt64) (hv : v.toNat < 2 ^ 32)
    (hs : sh.toNat < 2 ^ 32) :
    (remainder (low32 (v * m)) v sh p).toNat =
      (v.toNat * m.toNat % 2 ^ 32 + 2 ^ 32 -
        Transform.umulhi v.toNat sh.toNat * p.toNat % 2 ^ 32) % 2 ^ 32 := by
  rw [remainder, low32_toNat, UInt64.toNat_sub, low32_toNat, low32_toNat, UInt64.toNat_mul,
    UInt64.toNat_mul, high32_toNat hv hs]
  generalize v.toNat * m.toNat = x
  generalize Transform.umulhi v.toNat sh.toNat * p.toNat = y
  omega

/-- The multiplier is used only modulo `2^32`. -/
theorem times_toNat {v sh p : UInt64} (m : UInt64) (hv : v.toNat < 2 ^ 32)
    (hs : sh.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) :
    (times v m sh p).toNat = Transform.mulWord v.toNat m.toNat sh.toNat p.toNat := by
  have l : (remainder (low32 (v * m)) v sh p).toNat < 2 ^ 32 := low32_lt _
  rw [times, reduce_toNat l hp, remainder_toNat m hv hs]
  rfl

/-! ## Agreement with the word arithmetic -/

theorem addWord_word (a b p : ℕ) : Transform.addWord a b p < 2 ^ 32 := by
  unfold Transform.addWord
  dsimp only
  split <;> exact Nat.mod_lt _ (by decide)

theorem subWord_word (a b p : ℕ) : Transform.subWord a b p < 2 ^ 32 := by
  unfold Transform.subWord
  split <;> exact Nat.mod_lt _ (by decide)

theorem mulWord_word (v m s p : ℕ) : Transform.mulWord v m s p < 2 ^ 32 := by
  unfold Transform.mulWord
  dsimp only
  split <;> exact Nat.mod_lt _ (by decide)

private theorem word {n : ℕ} (h : n < 2 ^ 32) : (u n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (h.trans (by decide))

private theorem same {x : UInt64} {n : ℕ} (h : x.toNat = n) (l : n < 2 ^ 32) : x = u n :=
  UInt64.toNat_inj.mp (h.trans (word l).symm)

theorem plus_eq {a b p : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hp : p < 2 ^ 32) :
    plus (u a) (u b) (u p) = u (Transform.addWord a b p) := by
  refine same ?_ (addWord_word _ _ _)
  rw [plus_toNat _ _ (by rw [word hp]; exact hp), word ha, word hb, word hp]

theorem minus_eq {a b p : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hp : p < 2 ^ 32) :
    minus (u a) (u b) (u p) = u (Transform.subWord a b p) := by
  refine same ?_ (subWord_word _ _ _)
  rw [minus_toNat _ (by rw [word ha]; exact ha) (by rw [word hb]; exact hb), word ha, word hb,
    word hp]

theorem times_eq {v m sh p : ℕ} (hv : v < 2 ^ 32) (hm : m < 2 ^ 32) (hs : sh < 2 ^ 32)
    (hp : p < 2 ^ 32) :
    times (u v) (u m) (u sh) (u p) = u (Transform.mulWord v m sh p) := by
  refine same ?_ (mulWord_word _ _ _ _)
  rw [times_toNat _ (by rw [word hv]; exact hv) (by rw [word hs]; exact hs)
    (by rw [word hp]; exact hp), word hv, word hm, word hs, word hp]

/-- The compiled product of any 32-bit word with a canonical multiplier and its staged
Shoup constant. -/
theorem times_mod {v m p : ℕ} (hp1 : 1 < p) (hp : p < 2 ^ 31) (hv : v < 2 ^ 32) (hm : m < p) :
    times (u v) (u m) (u (Transform.shoupWord (Transform.shoup64 m p))) (u p) =
      u (v * m % p) := by
  rw [times_eq hv (by omega) (Transform.shoupWord_lt _) (by omega),
    Transform.mulWord_shoup64 hp1 hp hv hm]

/-! ## Agreement with the table operations -/

section
open Transform
variable {p : ℕ} [Fact p.Prime] (t : Table p)

omit [Fact p.Prime] in
include t in
private theorem modulus : p < 2 ^ 32 := t.small.trans (by decide)

include t

theorem plus_table (a b : ZMod p) :
    plus (u a.val) (u b.val) (u p) = u (Table.add a b).val := by
  have hp := modulus t
  rw [t.add_val, plus_eq (a.val_lt.trans hp) (b.val_lt.trans hp) hp]

theorem minus_table (a b : ZMod p) :
    minus (u a.val) (u b.val) (u p) = u (Table.sub a b).val := by
  have hp := modulus t
  rw [t.sub_val, minus_eq (a.val_lt.trans hp) (b.val_lt.trans hp) hp]

theorem times_table (a : ZMod p) {w : ℕ} (hw : w < p) :
    times (u a.val) (u w) (u (shoupWord (shoup64 w p))) (u p) = u (Table.times a w).val := by
  have hp := modulus t
  rw [t.times_val a hw, times_eq (a.val_lt.trans hp) (hw.trans hp) (shoupWord_lt _) hp]

/-- The value may be any 32-bit word, as for the scaling products of the inverse kernel. -/
theorem times_cast {v w : ℕ} (hv : v < 2 ^ 32) (hw : w < p) :
    times (u v) (u w) (u (shoupWord (shoup64 w p))) (u p) = u ((v : ZMod p) * w).val := by
  rw [times_mod (by have := t.valid; omega) t.small hv hw, ← Nat.cast_mul, ZMod.val_natCast]

theorem minusRev_table (a b : ZMod p) :
    minusRev (u a.val) (u b.val) (u p) = u (Table.sub a b).val := by
  rw [minusRev_eq, minus_table t]

theorem timesRev_table (a : ZMod p) {w : ℕ} (hw : w < p) :
    timesRev (u a.val) (u w) (u (shoupWord (shoup64 w p))) (u p) = u (Table.times a w).val := by
  rw [timesRev_eq, times_table t a hw]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
