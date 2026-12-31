import SigabaNeoStd.Lattices.GPU.Trapdoor.Proposal
import SigabaNeoStd.Lattices.CoinMaps

/-!
# Proposal fields from raw tape words

`candidate` and `resolve` in `cuda/gaussian.cuh` read one proposal from at most five
64-bit tape words `r`, `extra`, `a`, `b` and `d`:

* bits `0..15` of `r` select the geometric bucket,
* bit `16` of `r` selects the side,
* the offset is `(h > 2^21 ? extra : r >> 17) & (h - 1)` for a power of two `h`,
* the 192-bit comparison coin is `coin((r >> 38) << 38 | (a >> 26), b, d)`.

`decode` is this projection and `decode_law` shows that independent uniform words give
exactly uniform `Fields h (2^192)`. The words that a branch of the CUDA code does not read
are ignored by the projection, so they may be sampled later or not at all
(`decode_head`, `decode_extra`).

`coin3` is the three-word coin `coin(r, b, d)` of the perturbation comparison in
`cuda/perturb.cuh`. It is a bijection onto the 192-bit coins (`coin3_law`).
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability

/-- One 64-bit tape word. -/
abbrev Word64 := Fin (2^64)

/-- The proposal fields read from the words `r`, `extra`, `a`, `b` and `d`. -/
def decode (h : ℕ) [NeZero h] (w : Word64 × Word64 × Word64 × Word64 × Word64) :
    Fields h (2^192) :=
  (fun i ↦ w.1.val.testBit i.val,
   w.1.val.testBit 16,
   ⟨(if h > 2^21 then w.2.1.val else w.1.val / 2^17) % h, Nat.mod_lt _ (NeZero.pos h)⟩,
   ⟨w.1.val / 2^38 * 2^166 + w.2.2.1.val / 2^26 * 2^128 + w.2.2.2.1.val * 2^64 +
      w.2.2.2.2.val, by
    have := w.1.isLt
    have := w.2.2.1.isLt
    have := w.2.2.2.1.isLt
    have := w.2.2.2.2.isLt
    omega⟩)

/-- The three-word comparison coin `coin(r, b, d)`, most significant word first. -/
def coin3 (w : Word64 × Word64 × Word64) : Fin (2^192) :=
  ⟨w.1.val * 2^128 + w.2.1.val * 2^64 + w.2.2.val, by
    have := w.1.isLt
    have := w.2.1.isLt
    have := w.2.2.isLt
    omega⟩

section Projections

variable {h : ℕ} [NeZero h] (r extra a b d : Word64)

@[simp] theorem decode_bits (i : Fin 16) :
    (decode h (r, extra, a, b, d)).1 i = r.val.testBit i.val := rfl

@[simp] theorem decode_side : (decode h (r, extra, a, b, d)).2.1 = r.val.testBit 16 := rfl

theorem decode_offset : (decode h (r, extra, a, b, d)).2.2.1.val =
    (if h > 2^21 then extra.val else r.val / 2^17) % h := rfl

theorem decode_offset_small (hh : h ≤ 2^21) :
    (decode h (r, extra, a, b, d)).2.2.1.val = r.val / 2^17 % h := by
  have hn : ¬ 2^21 < h := by omega
  simp only [decode_offset, gt_iff_lt, hn, ↓reduceIte]

theorem decode_offset_large (hh : 2^21 < h) :
    (decode h (r, extra, a, b, d)).2.2.1.val = extra.val % h := by
  simp only [decode_offset, gt_iff_lt, hh, ↓reduceIte]

theorem decode_coin : (decode h (r, extra, a, b, d)).2.2.2.val =
    r.val / 2^38 * 2^166 + a.val / 2^26 * 2^128 + b.val * 2^64 + d.val := rfl

/-- The comparison coin is `coin((r >> 38) << 38 | (a >> 26), b, d)`. -/
theorem decode_coin_eq : (decode h (r, extra, a, b, d)).2.2.2 =
    coin3 (⟨r.val / 2^38 * 2^38 + a.val / 2^26, by have := r.isLt; have := a.isLt; omega⟩,
      b, d) := by
  apply Fin.ext
  simp only [decode_coin, coin3]
  omega

/-- The 26-bit prefix tested by `compare` is `r >> 38`. -/
theorem decode_prefix :
    (decode h (r, extra, a, b, d)).2.2.2.val / 2^166 = r.val / 2^38 := by
  have := a.isLt
  have := b.isLt
  have := d.isLt
  rw [decode_coin]
  omega

/-- The bucket bits, the side and the offset do not read the three tie words. -/
theorem decode_head (a' b' d' : Word64) :
    let x := decode h (r, extra, a, b, d)
    let y := decode h (r, extra, a', b', d')
    (x.1, x.2.1, x.2.2.1) = (y.1, y.2.1, y.2.2.1) := rfl

/-- A bucket of at most `2^21` points does not read the second proposal word. -/
theorem decode_extra (hh : h ≤ 2^21) (extra' : Word64) :
    decode h (r, extra, a, b, d) = decode h (r, extra', a, b, d) := by
  have hn : ¬ 2^21 < h := by omega
  simp only [decode, gt_iff_lt, hn, ↓reduceIte]

/-- The 26-bit prefix of the three-word coin is `r >> 38`. -/
theorem coin3_prefix : (coin3 (r, b, d)).val / 2^166 = r.val / 2^38 := by
  have := b.isLt
  have := d.isLt
  simp only [coin3]
  omega

end Projections

/-! ### Maps that preserve the uniform law -/

namespace Words

noncomputable section

variable {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
  [Nonempty γ] [Fintype δ] [Nonempty δ]

/-- The image of the uniform law is uniform. -/
def Balanced (f : α → β) : Prop :=
  (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β

theorem Balanced.equiv (e : α ≃ β) : Balanced e := PMF.uniformOfFintype_map_equiv e

theorem Balanced.comp {g : β → γ} {f : α → β} (hg : Balanced g) (hf : Balanced f) :
    Balanced (g ∘ f) := by
  have hf' : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := hf
  have hg' : (PMF.uniformOfFintype β).map g = PMF.uniformOfFintype γ := hg
  rw [Balanced, ← PMF.map_comp, hf', hg']

theorem Balanced.fst : Balanced (Prod.fst : α × β → α) := by
  rw [Balanced, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have h (x : α) : (PMF.uniformOfFintype β).map (fun _ ↦ x) = PMF.pure x := PMF.map_const _ x
  simp only [h, PMF.bind_pure]

theorem Balanced.snd : Balanced (Prod.snd : α × β → β) :=
  show Balanced (Prod.fst ∘ Equiv.prodComm α β) from
    Balanced.comp Balanced.fst (Balanced.equiv (Equiv.prodComm α β))

theorem Balanced.prodMap {f : α → β} {g : γ → δ} (hf : Balanced f) (hg : Balanced g) :
    Balanced (Prod.map f g) := by
  have hf' : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := hf
  have hg' : (PMF.uniformOfFintype γ).map g = PMF.uniformOfFintype δ := hg
  rw [Balanced, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Prod.map_apply]
  have h (x : α) : (PMF.uniformOfFintype γ).map (fun c ↦ (f x, g c)) =
      (PMF.uniformOfFintype δ).map (fun c ↦ (f x, c)) := by
    rw [← hg', PMF.map_comp]
    rfl
  simp only [h]
  rw [← PMF.uniformOfFintype_prod, ← hf', PMF.bind_map]
  rfl

/-- Reduction modulo `h`. -/
def reduce (h N : ℕ) [NeZero h] (x : Fin N) : Fin h := ⟨x.val % h, Nat.mod_lt _ (NeZero.pos h)⟩

theorem balanced_reduce {h N : ℕ} [NeZero h] [NeZero N] (hd : h ∣ N) :
    Balanced (reduce h N) := by
  obtain ⟨m, hm⟩ := hd
  rw [Nat.mul_comm] at hm
  subst hm
  have : NeZero m := ⟨fun h0 ↦ NeZero.ne (m * h) (by rw [h0, Nat.zero_mul])⟩
  exact Balanced.comp Balanced.snd (Balanced.equiv (finProdFinEquiv (m := m) (n := h)).symm)

end

/-! ### Bit fields of the words -/

/-- The fields of the first proposal word: bucket bits, side bit, 21 offset bits and the
26-bit comparison prefix. -/
def splitR : Word64 ≃ Fin (2^16) × Fin 2 × Fin (2^21) × Fin (2^26) where
  toFun r := (⟨r.val % 2^16, by omega⟩, ⟨r.val / 2^16 % 2, by omega⟩,
    ⟨r.val / 2^17 % 2^21, by omega⟩, ⟨r.val / 2^38, by have := r.isLt; omega⟩)
  invFun x := ⟨x.1.val + 2^16 * x.2.1.val + 2^17 * x.2.2.1.val + 2^38 * x.2.2.2.val, by
    have := x.1.isLt
    have := x.2.1.isLt
    have := x.2.2.1.isLt
    have := x.2.2.2.isLt
    omega⟩
  left_inv r := Fin.ext (by dsimp only; omega)
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨s, hs⟩, ⟨o, ho⟩, ⟨p, hp⟩⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The first tie word: the 38 bits that enter the coin and the 26 unused low bits. -/
def splitA : Word64 ≃ Fin (2^38) × Fin (2^26) where
  toFun a := (⟨a.val / 2^26, by have := a.isLt; omega⟩, ⟨a.val % 2^26, by omega⟩)
  invFun x := ⟨2^26 * x.1.val + x.2.val, by
    have := x.1.isLt
    have := x.2.isLt
    omega⟩
  left_inv a := Fin.ext (by dsimp only; omega)
  right_inv := by
    rintro ⟨⟨q, hq⟩, ⟨l, hl⟩⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨?_, ?_⟩ <;> omega

/-- The comparison coin from its prefix, the 38 bits of `a` and the two low words. -/
def joinCoin : Fin (2^26) × Fin (2^38) × Word64 × Word64 ≃ Fin (2^192) where
  toFun x := ⟨x.1.val * 2^166 + x.2.1.val * 2^128 + x.2.2.1.val * 2^64 + x.2.2.2.val, by
    have := x.1.isLt
    have := x.2.1.isLt
    have := x.2.2.1.isLt
    have := x.2.2.2.isLt
    omega⟩
  invFun c := (⟨c.val / 2^166, by have := c.isLt; omega⟩, ⟨c.val / 2^128 % 2^38, by omega⟩,
    ⟨c.val / 2^64 % 2^64, by omega⟩, ⟨c.val % 2^64, by omega⟩)
  left_inv := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  right_inv c := Fin.ext (by dsimp only; omega)

/-- `coin3` as a bijection. -/
def coin3Equiv : Word64 × Word64 × Word64 ≃ Fin (2^192) where
  toFun := coin3
  invFun c := (⟨c.val / 2^128, by have := c.isLt; omega⟩, ⟨c.val / 2^64 % 2^64, by omega⟩,
    ⟨c.val % 2^64, by omega⟩)
  left_inv := by
    rintro ⟨⟨r, hr⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩
    simp only [coin3, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  right_inv c := Fin.ext (by simp only [coin3]; omega)

theorem finTwoEquiv_eq (t : Fin 2) : finTwoEquiv t = decide (t.val = 1) := by
  fin_cases t <;> rfl

/-- The bit equivalence of `CoinMaps` reads the binary digits. -/
theorem bits_apply (x : Fin (2^16)) (i : Fin 16) :
    (bitsEquiv 16).symm x i = x.val.testBit i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact finTwoEquiv_eq _

/-- The word fields before the offset is reduced, with the unread parts split off. The
offset slot holds the 21 bits of `r`. -/
def arrange : Word64 × Word64 × Word64 × Word64 × Word64 ≃
    (Fin (2^16) × Fin 2 × Fin (2^21) × Fin (2^26) × Fin (2^38) × Word64 × Word64) ×
      (Word64 × Fin (2^26)) where
  toFun w := (((splitR w.1).1, (splitR w.1).2.1, (splitR w.1).2.2.1, (splitR w.1).2.2.2,
    (splitA w.2.2.1).1, w.2.2.2.1, w.2.2.2.2), (w.2.1, (splitA w.2.2.1).2))
  invFun y := (splitR.symm (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1), y.2.1,
    splitA.symm (y.1.2.2.2.2.1, y.2.2), y.1.2.2.2.2.2.1, y.1.2.2.2.2.2.2)
  left_inv w := by simp
  right_inv y := by simp

/-- Exchange the 21 offset bits of `r` with the second proposal word. -/
def exchange {X S O C E L : Type} : (X × S × O × C) × (E × L) ≃ (X × S × E × C) × (O × L) where
  toFun y := ((y.1.1, y.1.2.1, y.2.1, y.1.2.2.2), (y.1.2.2.1, y.2.2))
  invFun y := ((y.1.1, y.1.2.1, y.2.1, y.1.2.2.2), (y.1.2.2.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The last step: read the bits, reduce the offset and assemble the coin. -/
def finish (h N : ℕ) [NeZero h] :
    Fin (2^16) × Fin 2 × Fin N × Fin (2^26) × Fin (2^38) × Word64 × Word64 →
      Fields h (2^192) :=
  Prod.map (bitsEquiv 16).symm (Prod.map finTwoEquiv (Prod.map (reduce h N) joinCoin))

theorem balanced_finish {h N : ℕ} [NeZero h] [NeZero N] (hd : h ∣ N) :
    Balanced (finish h N) :=
  (Balanced.equiv _).prodMap ((Balanced.equiv _).prodMap
    ((balanced_reduce hd).prodMap (Balanced.equiv _)))

theorem decode_small {h : ℕ} [NeZero h] (hd : h ∣ 2^21) :
    decode h = finish h (2^21) ∘ Prod.fst ∘ arrange := by
  have hh : ¬ 2^21 < h := Nat.not_lt.mpr (Nat.le_of_dvd (by positivity) hd)
  funext w
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · have hi := i.isLt
    simp only [Function.comp_apply, finish, arrange, Equiv.coe_fn_mk, Prod.map_fst, bits_apply,
      splitR, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, decode]
  · simp only [Function.comp_apply, finish, arrange, Equiv.coe_fn_mk, Prod.map_fst,
      Prod.map_snd, finTwoEquiv_eq, splitR, decode, Nat.testBit_eq_decide_div_mod_eq]
  · simp only [Function.comp_apply, finish, arrange, Equiv.coe_fn_mk, Prod.map_fst,
      Prod.map_snd, reduce, splitR, decode, gt_iff_lt, hh, ↓reduceIte,
      Nat.mod_mod_of_dvd _ hd]
  · simp only [Function.comp_apply, finish, arrange, Equiv.coe_fn_mk, Prod.map_snd,
      joinCoin, splitR, splitA, decode]

theorem decode_large {h : ℕ} [NeZero h] (hh : 2^21 < h) :
    decode h = finish h (2^64) ∘ Prod.fst ∘ exchange ∘ arrange := by
  funext w
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · have hi := i.isLt
    simp only [Function.comp_apply, finish, arrange, exchange, Equiv.coe_fn_mk, Prod.map_fst,
      bits_apply, splitR, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, decode]
  · simp only [Function.comp_apply, finish, arrange, exchange, Equiv.coe_fn_mk, Prod.map_fst,
      Prod.map_snd, finTwoEquiv_eq, splitR, decode, Nat.testBit_eq_decide_div_mod_eq]
  · simp only [Function.comp_apply, finish, arrange, exchange, Equiv.coe_fn_mk, Prod.map_fst,
      Prod.map_snd, reduce, decode, gt_iff_lt, hh, ↓reduceIte]
  · simp only [Function.comp_apply, finish, arrange, exchange, Equiv.coe_fn_mk, Prod.map_snd,
      joinCoin, splitR, splitA, decode]

end Words

open Words in
/-- Independent uniform words decode to exactly uniform proposal fields. -/
theorem decode_law {h : ℕ} [NeZero h] (hp : ∃ k ≤ 64, h = 2^k) :
    (PMF.uniformOfFintype (Word64 × Word64 × Word64 × Word64 × Word64)).map (decode h) =
      PMF.uniformOfFintype (Fields h (2^192)) := by
  obtain ⟨k, hk, hh⟩ := hp
  by_cases hs : k ≤ 21
  · have hd : h ∣ 2^21 := hh ▸ pow_dvd_pow 2 hs
    rw [decode_small hd]
    exact (balanced_finish hd).comp (Balanced.fst.comp (Balanced.equiv arrange))
  · have hd : h ∣ 2^64 := hh ▸ pow_dvd_pow 2 hk
    have hl : 2^21 < h := hh ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [decode_large hl]
    exact (balanced_finish hd).comp
      (Balanced.fst.comp ((Balanced.equiv exchange).comp (Balanced.equiv arrange)))

/-- Three independent uniform words give an exactly uniform 192-bit coin. -/
theorem coin3_law :
    (PMF.uniformOfFintype (Word64 × Word64 × Word64)).map coin3 =
      PMF.uniformOfFintype (Fin (2^192)) :=
  PMF.uniformOfFintype_map_equiv Words.coin3Equiv

/-- Distinct word triples give distinct coins. -/
theorem coin3_injective : Function.Injective coin3 := Words.coin3Equiv.injective

end SigabaNeo.Lattices.GPU.Trapdoor
