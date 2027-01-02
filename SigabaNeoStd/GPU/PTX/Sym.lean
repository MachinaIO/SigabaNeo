import SigabaNeoStd.GPU.PTX.Alu
import SigabaNeoStd.GPU.PTX.Rem

/-!
# Symbolic Execution of Single-Thread PTX Kernels (`PtxSym.Sym`)

A kernel state is abstracted by an association list from registers to `UInt64` values (`Abs`).
`wp` executes a straight-line block of ALU instructions and 64-bit loads on that list, and
`Abs.block` is its soundness theorem. `Abs.rem` runs the 27-instruction `rem_u128_norm` block,
`Abs.jump`, `Abs.taken` and `Abs.fall` run branches, `Abs.store` runs a 64-bit output store,
and `Reach.loop` composes iterations. Standard axioms only.
-/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Symbolic values -/

abbrev SymRegs := List (ℕ × UInt64)
abbrev PInstr := Guard Reg × Instr Reg

def look : SymRegs → ℕ → Option UInt64
  | [], _ => none
  | (a, v) :: t, r => cond (Nat.beq a r) (some v) (look t r)

/-- `x + k`, with `x` itself at `k = 0`. -/
def off (x : UInt64) : ℕ → UInt64
  | 0 => x
  | k + 1 => x + UInt64.ofNat (k + 1)

theorem off_eq (x : UInt64) (k : ℕ) : off x k = x + UInt64.ofNat k := by
  cases k with
  | zero => simp [off]
  | succ k => rfl

/-- High word of the 128-bit product. -/
def hi64 (x y : UInt64) : UInt64 := UInt64.ofNat (x.toNat * y.toNat / 2 ^ 64)

def shl64 (x y : UInt64) : UInt64 :=
  UInt64.ofNat ((x.toNat <<< Nat.min (y.toNat % 2 ^ 32) 64) % 2 ^ 64)

/-- Left shift of the low 32 bits. -/
def shl32 (x y : UInt64) : UInt64 :=
  UInt64.ofNat ((x.toNat <<< Nat.min (y.toNat % 2 ^ 32) 32) % 2 ^ 32)

def low32 (x : UInt64) : UInt64 := UInt64.ofNat (x.toNat % 2 ^ 32)

/-- Logical right shift of the low `w` bits. -/
def shrw (w : ℕ) (x y : UInt64) : UInt64 :=
  UInt64.ofNat ((x.toNat % 2 ^ w) >>> Nat.min (y.toNat % 2 ^ 32) w)

def symSrc (ρ : SymRegs) : Src ℕ → Option UInt64
  | .reg r => look ρ r
  | .imm n => cond (Nat.blt n 18446744073709551616) (some (UInt64.ofNat n)) none
  | .disp r w (Int.ofNat k) => cond (Nat.beq w 64) ((look ρ r).map fun x => off x k) none
  | _ => none

def symSrcs (ρ : SymRegs) : List (Src ℕ) → Option (List UInt64)
  | [] => some []
  | a :: t => (symSrc ρ a).bind fun x => (symSrcs ρ t).map (x :: ·)

def symOp : AluOp → List UInt64 → Option UInt64
  | .mov, [x] => some x
  | .add w, [x, y] => cond (Nat.beq w 64) (some (x + y))
      (cond (Nat.beq w 32) (some (low32 (x + y))) none)
  | .sub w, [x, y] => cond (Nat.beq w 64) (some (x - y))
      (cond (Nat.beq w 32) (some (low32 (x - y))) none)
  | .mulLo w, [x, y] => cond (Nat.beq w 64) (some (x * y))
      (cond (Nat.beq w 32) (some (low32 (x * y))) none)
  | .madLo 32, [x, y, z] => some (low32 (x * y + z))
  | .mulHi w false, [x, y] => cond (Nat.beq w 64) (some (hi64 x y)) none
  | .and w, [x, y] => cond (Nat.beq w 64) (some (x &&& y)) (cond (Nat.beq w 1) (some ((x &&& y) &&& 1))
      (cond (Nat.beq w 32) (some (low32 (x &&& y))) none))
  | .or w, [x, y] => cond (Nat.beq w 1) (some ((x ||| y) &&& 1)) (cond (Nat.beq w 32) (some (low32 (x ||| y)))
      (cond (Nat.beq w 64) (some (x ||| y)) none))
  | .shl w, [x, y] => cond (Nat.beq w 64) (some (shl64 x y)) (cond (Nat.beq w 32) (some (shl32 x y)) none)
  | .shr w false, [x, y] =>
      cond (Nat.beq w 64) (some (shrw 64 x y)) (cond (Nat.beq w 32) (some (shrw 32 x y)) none)
  | .selp, [x, y, z] => some (if z = 0 then y else x)
  | .setp .lt w false, [x, y] => cond (Nat.beq w 64) (some (if x.toNat < y.toNat then 1 else 0)) none
  | .setp .eq w true, [x, y] => cond (Nat.beq w 64) (some (if x = y then 1 else 0))
      (cond (Nat.beq w 32) (some (if x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 then 1 else 0)) none)
  | .setp .ne w true, [x, y] => cond (Nat.beq w 64) (some (if x = y then 0 else 1))
      (cond (Nat.beq w 32) (some (if x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 then 0 else 1)) none)
  | .setp .ge w false, [x, y] => cond (Nat.beq w 64) (some (if y.toNat ≤ x.toNat then 1 else 0))
      (cond (Nat.beq w 32) (some (if y.toNat % 2 ^ 32 ≤ x.toNat % 2 ^ 32 then 1 else 0)) none)
  | .cvt 32 64 false, [x] => some (low32 x)
  | .cvt 64 32 false, [x] => some (low32 x)
  | .max w false, [x, y] => cond (Nat.beq w 64) (some (if x.toNat < y.toNat then y else x)) none
  | .setp .eq w false, [x, y] => cond (Nat.beq w 64) (some (if x = y then 1 else 0)) none
  | _, _ => none

private theorem ite_one_zero_toNat (p : Prop) [Decidable p] :
    (if p then (1 : UInt64) else 0).toNat = if p then 1 else 0 := by split_ifs <;> rfl

private theorem and_pow {x y : ℕ} (hx : x < 2 ^ 64) : (x &&& y) % 2 ^ 64 = x &&& y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hx)

theorem low32_toNat (x : UInt64) : (low32 x).toNat = x.toNat % 2 ^ 32 := by
  rw [low32, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

theorem shrw_toNat {w : ℕ} (x y : UInt64) :
    (shrw w x y).toNat = (x.toNat % 2 ^ w) >>> Nat.min (y.toNat % 2 ^ 32) w := by
  have h : (x.toNat % 2 ^ w) >>> Nat.min (y.toNat % 2 ^ 32) w < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)) x.toNat_lt
  rw [shrw, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem alu_setp_eq_32 (x y : ℕ) :
    AluOp.apply (.setp .eq 32 true) [x, y] = if x % 2 ^ 32 = y % 2 ^ 32 then 1 else 0 := by
  unfold AluOp.apply Cmp.on Cmp.test toInt
  simp only [↓reduceIte, beq_iff_eq]
  have hx := Nat.mod_lt x (show 0 < 2 ^ 32 by decide)
  have hy := Nat.mod_lt y (show 0 < 2 ^ 32 by decide)
  split_ifs <;> omega

theorem symOp_sound {o : AluOp} {xs : List UInt64} {v : UInt64} (h : symOp o xs = some v) :
    o.apply (xs.map UInt64.toNat) = v.toNat ∧ o.unspec (xs.map UInt64.toNat) = none ∧
      xs.length = o.arity := by
  unfold symOp at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw' : Nat.beq w 32 <;> rw [hw'] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw'
      refine ⟨?_, rfl, rfl⟩
      change (x.toNat + y.toNat) % 2^32 = _
      rw [low32_toNat, UInt64.toNat_add, Nat.mod_mod_of_dvd _ (by decide)]
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨alu_add_u64 x y, rfl, rfl⟩
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw' : Nat.beq w 32 <;> rw [hw'] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw'
      refine ⟨?_, rfl, rfl⟩
      change ofInt 32 ((x.toNat : ℤ) - y.toNat) = _
      rw [low32_toNat, ← ofInt_sub_u64]
      unfold ofInt
      norm_num
      omega
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨alu_sub_u64 x y, rfl, rfl⟩
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw' : Nat.beq w 32 <;> rw [hw'] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw'
      refine ⟨?_, rfl, rfl⟩
      change (x.toNat * y.toNat) % 2^32 = _
      rw [low32_toNat, UInt64.toNat_mul, Nat.mod_mod_of_dvd _ (by decide)]
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨alu_mulLo_u64 x y, rfl, rfl⟩
  · rename_i x y z
    cases h
    refine ⟨?_, rfl, rfl⟩
    change (x.toNat * y.toNat + z.toNat) % 2^32 = _
    rw [low32_toNat, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_add_mod,
      Nat.mod_mod_of_dvd _ (by decide)]
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h <;> cases h
    obtain rfl := Nat.eq_of_beq_eq_true hw
    refine ⟨(alu_mulHi_u64 x y).trans ?_, rfl, rfl⟩
    have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.toNat_lt y.toNat_lt)
    rw [hi64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw1 : Nat.beq w 1 <;> rw [hw1] at h
      · cases hw2 : Nat.beq w 32 <;> rw [hw2] at h <;> cases h
        obtain rfl := Nat.eq_of_beq_eq_true hw2
        refine ⟨?_, rfl, rfl⟩
        change (x.toNat &&& y.toNat) % 2 ^ 32 = _
        rw [low32_toNat, UInt64.toNat_and]
      · cases h
        obtain rfl := Nat.eq_of_beq_eq_true hw1
        refine ⟨?_, rfl, rfl⟩
        change (x.toNat &&& y.toNat) % 2 ^ 1 = _
        rw [UInt64.toNat_and, UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨alu_and_u64 x y, rfl, rfl⟩
  · rename_i w x y
    cases hw1 : Nat.beq w 1 <;> rw [hw1] at h
    · cases hw2 : Nat.beq w 32 <;> rw [hw2] at h
      · cases hw : Nat.beq w 64 <;> rw [hw] at h <;> cases h
        obtain rfl := Nat.eq_of_beq_eq_true hw
        refine ⟨?_, rfl, rfl⟩
        change (x.toNat ||| y.toNat) % 2 ^ 64 = _
        rw [← UInt64.toNat_or, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
      · cases h
        obtain rfl := Nat.eq_of_beq_eq_true hw2
        refine ⟨?_, rfl, rfl⟩
        change (x.toNat ||| y.toNat) % 2 ^ 32 = _
        rw [low32_toNat, UInt64.toNat_or]
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw1
      refine ⟨?_, rfl, rfl⟩
      change (x.toNat ||| y.toNat) % 2 ^ 1 = _
      rw [UInt64.toNat_and, UInt64.toNat_or, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw1 : Nat.beq w 32 <;> rw [hw1] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw1
      refine ⟨?_, rfl, rfl⟩
      rw [shl32, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64))]; rfl
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      refine ⟨?_, rfl, rfl⟩
      rw [shl64, UInt64.toNat_ofNat', Nat.mod_mod]; rfl
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw1 : Nat.beq w 32 <;> rw [hw1] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw1
      exact ⟨(shrw_toNat x y).symm, rfl, rfl⟩
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨(shrw_toNat x y).symm, rfl, rfl⟩
  · rename_i x y z
    cases h
    refine ⟨?_, rfl, rfl⟩
    change (if z.toNat = 0 then y.toNat else x.toNat) = _
    by_cases hz : z = 0
    · subst hz; rfl
    · have : z.toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp h0)
      rw [ite_eq_right hz, ite_eq_right this]
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h <;> cases h
    obtain rfl := Nat.eq_of_beq_eq_true hw
    exact ⟨(alu_setp_lt_u64 x y).trans (ite_one_zero_toNat _).symm, rfl, rfl⟩
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw1 : Nat.beq w 32 <;> rw [hw1] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw1
      exact ⟨(alu_setp_eq_32 _ _).trans (ite_one_zero_toNat _).symm, rfl, rfl⟩
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      refine ⟨(alu_setp_eq_u64 x y).trans ?_, rfl, rfl⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x.toNat ≠ y.toNat := fun h0 => hxy (UInt64.toNat_inj.mp h0)
        rw [ite_eq_right hxy, ite_eq_right this]; rfl
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw' : Nat.beq w 32 <;> rw [hw'] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw'
      refine ⟨?_, rfl, rfl⟩
      change AluOp.apply (.setp .ne 32 true) [x.toNat, y.toNat] = _
      unfold AluOp.apply Cmp.on Cmp.test toInt
      simp only [↓reduceIte, bne_iff_ne]
      have hx := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
      have hy := Nat.mod_lt y.toNat (show 0 < 2 ^ 32 by decide)
      split_ifs <;> first | rfl | omega
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      refine ⟨(alu_setp_ne_u64 x y).trans ?_, rfl, rfl⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x.toNat ≠ y.toNat := fun h0 => hxy (UInt64.toNat_inj.mp h0)
        rw [ite_eq_right hxy, ite_eq_left this]; rfl
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h
    · cases hw' : Nat.beq w 32 <;> rw [hw'] at h <;> cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw'
      refine ⟨?_, rfl, rfl⟩
      change AluOp.apply (.setp .ge 32 false) [x.toNat,y.toNat] = _
      simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, Nat.cast_le, ite_one_zero_toNat]
    · cases h
      obtain rfl := Nat.eq_of_beq_eq_true hw
      exact ⟨(alu_setp_ge_u64 x y).trans (ite_one_zero_toNat _).symm, rfl, rfl⟩
  · rename_i x
    cases h
    refine ⟨?_, rfl, rfl⟩
    change (x.toNat % 2 ^ 64) % 2 ^ 32 = _
    rw [Nat.mod_eq_of_lt x.toNat_lt, low32_toNat]
  · rename_i x
    cases h
    refine ⟨?_, rfl, rfl⟩
    change (x.toNat % 2 ^ 32) % 2 ^ 64 = _
    rw [low32_toNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h <;> cases h
    obtain rfl := Nat.eq_of_beq_eq_true hw
    refine ⟨?_, rfl, rfl⟩
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hc : (Cmp.gt.on 64 false y.toNat x.toNat = true) ↔ x.toNat < y.toNat := by
      unfold Cmp.on Cmp.test
      simp only [Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq,
        Nat.cast_lt]
    change (if Cmp.gt.on 64 false y.toNat x.toNat then y.toNat % 2 ^ 64 else x.toNat % 2 ^ 64) = _
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    simp only [hc]
    split_ifs <;> rfl
  · rename_i w x y
    cases hw : Nat.beq w 64 <;> rw [hw] at h <;> cases h
    obtain rfl := Nat.eq_of_beq_eq_true hw
    refine ⟨?_, rfl, rfl⟩
    have hc : (Cmp.eq.on 64 false x.toNat y.toNat = true) ↔ x = y := by
      unfold Cmp.on Cmp.test
      simp only [Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt,
        beq_iff_eq, Nat.cast_inj, UInt64.toNat_inj]
    change (if Cmp.eq.on 64 false x.toNat y.toNat then 1 else 0) = _
    simp only [hc]
    split_ifs <;> rfl
  · cases h

/-! ## 2. Reachability with a word-level write log -/

section Machine

variable {T : Type} [Subsingleton T] [Inhabited T]
  {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop}

/-- `st'` is reachable from `st`, writing exactly the output words `ws` (word index, value). -/
def Reach (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (st st' : TState Reg)
    (ws : List (ℕ × UInt64)) : Prop :=
  ∃ seg : PtxSeg P 1 WL st st' (fun l => ∃ kv ∈ ws, ∃ j < 8, l = .heap 6 (8 * kv.1 + j)),
    ∀ kv ∈ ws, ∀ j < 8, HasWrite seg.tr 6 (8 * kv.1 + j)
      (((kv.2 >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8)

theorem Reach.ofSeg {st st' : TState Reg} (seg : PtxSeg P 1 WL st st' (fun _ => False)) :
    Reach P WL st st' [] :=
  ⟨seg.weakenWritten (fun _ h => h.elim), fun _ h => by cases h⟩

theorem Reach.refl (st : TState Reg) : Reach P WL st st [] := .ofSeg (.nil st)

theorem Reach.trans {a b c : TState Reg} {w1 w2 : List (ℕ × UInt64)}
    (h1 : Reach P WL a b w1) (h2 : Reach P WL b c w2)
    (hd : ∀ x ∈ w1, ∀ y ∈ w2, x.1 ≠ y.1) : Reach P WL a c (w1 ++ w2) := by
  obtain ⟨s1, f1⟩ := h1
  obtain ⟨s2, f2⟩ := h2
  refine ⟨(s1.trans s2 ?_).weakenWritten ?_, ?_⟩
  · rintro l ⟨x, hx, j, hj, rfl⟩ ⟨y, hy, i, hi, he⟩
    injection he with _ he
    exact hd x hx y hy (by omega)
  · rintro l (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, List.mem_append_left _ hx, h⟩
    · exact ⟨x, List.mem_append_right _ hx, h⟩
  · intro kv hkv j hj
    rcases List.mem_append.mp hkv with h | h
    · exact HasWrite.append_left (f1 kv h j hj)
    · exact HasWrite.append_right (f2 kv h j hj)

theorem Reach.andThen {a b c : TState Reg} {w : List (ℕ × UInt64)}
    (h1 : Reach P WL a b []) (h2 : Reach P WL b c w) : Reach P WL a c w :=
  h1.trans h2 (fun _ h => by cases h)

theorem Reach.andThen' {a b c : TState Reg} {w : List (ℕ × UInt64)}
    (h1 : Reach P WL a b w) (h2 : Reach P WL b c []) : Reach P WL a c w := by
  simpa using h1.trans h2 (fun _ _ _ h => by cases h)

/-- Loop without output writes. -/
theorem Reach.loop0 {n : ℕ} (I : ℕ → TState Reg → Prop)
    (hstep : ∀ j < n, ∀ st, I j st → ∃ st', Reach P WL st st' [] ∧ I (j + 1) st')
    {st : TState Reg} (h0 : I 0 st) : ∃ st', Reach P WL st st' [] ∧ I n st' := by
  have H : ∀ m ≤ n, ∃ st', Reach P WL st st' [] ∧ I m st' := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨st, .refl st, h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨s1, r1, i1⟩ := ih (by omega)
      obtain ⟨s2, r2, i2⟩ := hstep m (by omega) s1 i1
      exact ⟨s2, r1.andThen r2, i2⟩
  exact H n le_rfl

/-- Loop writing output word `k` in iteration `k`. -/
theorem Reach.loop {n : ℕ} (I : ℕ → TState Reg → Prop) (f : ℕ → UInt64)
    (hstep : ∀ k < n, ∀ st, I k st → ∃ st', Reach P WL st st' [(k, f k)] ∧ I (k + 1) st')
    {st : TState Reg} (h0 : I 0 st) :
    ∃ st', Reach P WL st st' ((List.range n).map fun k => (k, f k)) ∧ I n st' := by
  have H : ∀ m ≤ n, ∃ st', Reach P WL st st' ((List.range m).map fun k => (k, f k)) ∧ I m st' := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨st, .refl st, h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨s1, r1, i1⟩ := ih (by omega)
      obtain ⟨s2, r2, i2⟩ := hstep m (by omega) s1 i1
      refine ⟨s2, ?_, i2⟩
      rw [List.range_succ, List.map_append]
      refine r1.trans r2 fun x hx y hy => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact Nat.ne_of_lt (List.mem_range.mp hk)
  exact H n le_rfl

/-! ## 3. Memory facts -/

/-- A `.param` load of 8 bytes at `x` yields `v`. -/
def RdP (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (x v : UInt64) : Prop :=
  ∃ name, (P.env default).elems (.sp .param) 8 1 x.toNat =
      some [(List.range 8).map fun j => .byte name none j] ∧
    (∀ j < 8, ¬ WL (.byte name none j)) ∧
    ∀ j < 8, P.init (.byte name none j) = .num (bits v.toNat (8 * j) 8)

/-- A `.global` load of `w` bytes at `x` yields `v`. -/
def RdHeap (w : ℕ) (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (x v : UInt64) : Prop :=
  ∃ k o, (P.env default).elems (.sp .global) w 1 x.toNat =
      some [(List.range w).map fun j => .heap k (o + j)] ∧
    (∀ j < w, ¬ WL (.heap k (o + j))) ∧
    ∀ j < w, P.init (.heap k (o + j)) = .num (bits v.toNat (8 * j) 8)

abbrev RdG (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) := RdHeap 8 P WL
abbrev Rd32 (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) := RdHeap 4 P WL

/-- A `.global` load of one byte at `x` yields `v`. -/
def RdB (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (x v : UInt64) : Prop :=
  ∃ k o, ∃ b : UInt8, (P.env default).elems (.sp .global) 1 1 x.toNat =
      some [(List.range 1).map fun j => .heap k (o + j)] ∧
    ¬ WL (.heap k o) ∧ P.init (.heap k o) = .num b.toNat ∧ v = UInt64.ofNat b.toNat

/-- Output word `k` lives at address `x` and may be written. -/
def WrG (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (x : UInt64) (k : ℕ) : Prop :=
  (P.env default).elems (.sp .global) 8 1 x.toNat =
      some [(List.range 8).map fun j => .heap 6 (8 * k + j)] ∧
    ∀ j < 8, WL (.heap 6 (8 * k + j))

/-! ## 4. Abstract states and block execution -/

/-- `st` is at line `pc`, has not faulted, and holds the values `ρ` lists. -/
def Abs (st : TState Reg) (pc : ℕ) (ρ : SymRegs) : Prop :=
  st.fault = false ∧ st.pc = pc ∧ ∀ r v, look ρ r = some v → st.regs r = some v.toNat

theorem Abs.sub {st : TState Reg} {pc : ℕ} {ρ ρ' : SymRegs} (h : Abs st pc ρ)
    (hs : ∀ r v, look ρ' r = some v → look ρ r = some v) : Abs st pc ρ' :=
  ⟨h.1, h.2.1, fun r v hv => h.2.2 r v (hs r v hv)⟩

/-- Every pair of the second list is held by the first. -/
def Live (ρ : SymRegs) : SymRegs → Prop
  | [] => True
  | (r, v) :: t => look ρ r = some v ∧ Live ρ t

theorem Live.sub {ρ : SymRegs} : ∀ {ρ' : SymRegs}, Live ρ ρ' →
    ∀ r v, look ρ' r = some v → look ρ r = some v
  | [], _, _, _, h => by cases h
  | (a, x) :: t, ⟨h1, h2⟩, r, v, h => by
    unfold look at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact Live.sub h2 r v h
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases h; exact h1

/-- Weakest precondition of a straight-line block. `vs` lists the values its loads return. -/
def wp (G Pm B H : UInt64 → UInt64 → Prop) : List PInstr → SymRegs → List UInt64 → (SymRegs → Prop) → Prop
  | [], ρ, _, Q => Q ρ
  | (none, .alu o d srcs) :: is, ρ, vs, Q =>
    match (symSrcs ρ srcs).bind (symOp o) with
    | some v => wp G Pm B H is ((d, v) :: ρ) vs Q
    | none => False
  | (none, .ld .weak (.sp .global) 8 [d] a) :: is, ρ, v :: vs, Q =>
    match symSrc ρ a with
    | some x => G x v ∧ wp G Pm B H is ((d, v) :: ρ) vs Q
    | none => False
  | (none, .ld .weak (.sp .global) 4 [d] a) :: is, ρ, v :: vs, Q =>
    match symSrc ρ a with
    | some x => H x v ∧ v.toNat < 2^32 ∧ wp G Pm B H is ((d, v) :: ρ) vs Q
    | none => False
  | (none, .ld .weak (.sp .param) 8 [d] a) :: is, ρ, v :: vs, Q =>
    match symSrc ρ a with
    | some x => Pm x v ∧ wp G Pm B H is ((d, v) :: ρ) vs Q
    | none => False
  | (none, .ld .weak (.sp .global) 1 [d] a) :: is, ρ, v :: vs, Q =>
    match symSrc ρ a with
    | some x => B x v ∧ wp G Pm B H is ((d, v) :: ρ) vs Q
    | none => False
  | _, _, _, _ => False

omit [Subsingleton T] in
theorem symSrc_sound {st : TState Reg} {pc : ℕ} {ρ : SymRegs} (h : Abs st pc ρ)
    {a : Src ℕ} {x : UInt64} (ha : symSrc ρ a = some x) :
    st.val (P.env default) a = some x.toNat := by
  unfold symSrc at ha
  split at ha
  · exact h.2.2 _ _ ha
  · rename_i n
    cases hn : Nat.blt n 18446744073709551616 <;> rw [hn] at ha <;> cases ha
    have hlt : n < 2 ^ 64 := Nat.le_of_ble_eq_true hn
    change some n = some (UInt64.ofNat n).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · rename_i r w k
    cases hw : Nat.beq w 64 <;> rw [hw] at ha
    · cases ha
    · obtain rfl := Nat.eq_of_beq_eq_true hw
      simp only [Bool.cond_true, Option.map_eq_some_iff] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      change (st.regs r).map (fun v => ofInt 64 ((v : ℤ) + (k : ℤ))) = _
      rw [h.2.2 _ _ hy, off_eq, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
      change some (ofInt 64 ((y.toNat : ℤ) + (k : ℤ))) = _
      rw [← Int.natCast_add]
      unfold ofInt
      rw [show ((2 : ℤ) ^ 64) = ((2 ^ 64 : ℕ) : ℤ) by norm_num, ← Int.natCast_mod, Int.toNat_natCast]
  · cases ha

omit [Subsingleton T] in
theorem symSrcs_sound {st : TState Reg} {pc : ℕ} {ρ : SymRegs} (h : Abs st pc ρ) :
    ∀ {as : List (Src ℕ)} {xs : List UInt64}, symSrcs ρ as = some xs →
      as.mapM (st.val (P.env default)) = some (xs.map UInt64.toNat) ∧ as.length = xs.length
  | [], _, ha => by cases ha; exact ⟨rfl, rfl⟩
  | a :: t, xs, ha => by
    unfold symSrcs at ha
    obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨h1, h2⟩ := symSrcs_sound h hys
    refine ⟨?_, by simp [h2]⟩
    rw [List.mapM_cons, symSrc_sound (P := P) h hx, h1]; rfl

theorem Abs.set {st : TState Reg} {pc : ℕ} {ρ : SymRegs} (h : Abs st pc ρ) (d : ℕ) (v : UInt64) :
    Abs (st.set d v.toNat).adv (pc + 1) ((d, v) :: ρ) := by
  refine ⟨h.1, congrArg (· + 1) h.2.1, fun r x hx => ?_⟩
  unfold look at hx
  cases hb : Nat.beq d r <;> rw [hb] at hx
  · have hne : r ≠ d := fun he => by subst he; simp at hb
    rw [tstate_adv_regs, tstate_set_regs_ne _ hne]
    exact h.2.2 r x hx
  · obtain rfl := Nat.eq_of_beq_eq_true hb
    cases hx
    rw [tstate_adv_regs, tstate_set_regs_eq]

private theorem wp_sound : ∀ (is : List PInstr) {st : TState Reg} {pc : ℕ} {ρ : SymRegs}
    {vs : List UInt64} {Q : SymRegs → Prop}, Abs st pc ρ →
    (∀ i (hi : i < is.length), (P.env default).code[pc + i]? = some is[i]) →
    wp (RdG P WL) (RdP P WL) (RdB P WL) (Rd32 P WL) is ρ vs Q →
    ∃ st' ρ', Reach P WL st st' [] ∧ Abs st' (pc + is.length) ρ' ∧ Q ρ'
  | [], st, pc, ρ, vs, Q, h, _, hw => by
    unfold wp at hw
    exact ⟨st, ρ, .refl st, h, hw⟩
  | (g, i) :: is, st, pc, ρ, vs, Q, h, hc, hw => by
    have hc0 : (P.env default).code[st.pc]? = some (g, i) := by
      rw [h.2.1]; exact hc 0 (Nat.succ_pos _)
    have hcs : ∀ j (hj : j < is.length), (P.env default).code[pc + 1 + j]? = some is[j] := fun j hj => by
      have := hc (j + 1) (Nat.succ_lt_succ hj)
      rw [show pc + 1 + j = pc + (j + 1) by omega]; exact this
    have fin : ∀ {d : ℕ} {v : UInt64} {vs' : List UInt64},
        PtxSeg P 1 WL st (st.set d v.toNat).adv (fun _ => False) →
        wp (RdG P WL) (RdP P WL) (RdB P WL) (Rd32 P WL) is ((d, v) :: ρ) vs' Q →
        ∃ st' ρ', Reach P WL st st' [] ∧ Abs st' (pc + ((g, i) :: is).length) ρ' ∧ Q ρ' := by
      intro d v vs' seg hw'
      obtain ⟨s2, ρ2, r2, a2, q2⟩ := wp_sound is (h.set d v) hcs hw'
      refine ⟨s2, ρ2, (Reach.ofSeg seg).andThen r2, ?_, q2⟩
      rw [List.length_cons, show pc + (is.length + 1) = pc + 1 + is.length by omega]; exact a2
    unfold wp at hw
    split at hw
    · rename_i heq; cases heq
    · rename_i heq; cases heq
      split at hw
      · rename_i v hv
        obtain ⟨xs, hxs, hop⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨h1, h2, h3⟩ := symOp_sound hop
        obtain ⟨m1, m2⟩ := symSrcs_sound (P := P) h hxs
        exact fin (PtxSeg.alu h.1 hc0 (m2.trans h3) m1 h2 h1) hw
      · exact hw.elim
    · rename_i heq; cases heq
      split at hw
      · rename_i x hx
        obtain ⟨⟨k, o, he, hn, hi⟩, hw⟩ := hw
        exact fin (PtxSeg.ldHeap 8 h.1 hc0 (symSrc_sound (P := P) h hx) he hn (UInt64.toNat_lt _) hi) hw
      · exact hw.elim
    · rename_i heq; cases heq
      split at hw
      · rename_i x hx
        obtain ⟨⟨k, o, he, hn, hi⟩, hv, hw⟩ := hw
        exact fin (PtxSeg.ldHeap 4 h.1 hc0 (symSrc_sound (P := P) h hx) he hn hv hi) hw
      · exact hw.elim
    · rename_i heq; cases heq
      split at hw
      · rename_i x hx
        obtain ⟨⟨k, he, hn, hi⟩, hw⟩ := hw
        exact fin (PtxSeg.ldParam64 h.1 hc0 (symSrc_sound (P := P) h hx) he hn (UInt64.toNat_lt _) hi) hw
      · exact hw.elim
    · rename_i heq; cases heq
      split at hw
      · rename_i x hx
        obtain ⟨⟨k, o, b, he, hn, hi, rfl⟩, hw⟩ := hw
        refine fin ?_ hw
        have e : (UInt64.ofNat b.toNat).toNat = b.toNat := by
          have := b.toNat_lt
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [e]
        exact PtxSeg.ldHeap8 h.1 hc0 (symSrc_sound (P := P) h hx) he hn hi
      · exact hw.elim
    · exact hw.elim

/-- **Block execution**: run `n` lines from `pc` and keep the live registers `ρ'`. -/
theorem Abs.block {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc : ℕ}
    {ρ : SymRegs} (h : Abs st pc ρ) (n : ℕ) (vs : List UInt64) (ρ' : SymRegs)
    (hlen : ((C.drop pc).take n).length = n)
    (hw : wp (RdG P WL) (RdP P WL) (RdB P WL) (Rd32 P WL) ((C.drop pc).take n) ρ vs (fun σ => Live σ ρ')) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (pc + n) ρ' := by
  obtain ⟨s, σ, r, a, q⟩ := wp_sound ((C.drop pc).take n) h (fun i hi => by
    rw [hC, List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _) hw
  rw [hlen] at a
  exact ⟨s, r, a.sub q.sub⟩

/-! ## 5. Branches, stores and the remainder block -/

theorem Abs.jump {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc t : ℕ}
    {ρ : SymRegs} (h : Abs st pc ρ) (hi : C[pc]? = some (none, .bra t)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' t ρ :=
  ⟨_, .ofSeg (PtxSeg.braTaken (tgt := t) h.1 (by rw [hC, h.2.1]; exact hi) rfl), h.1, rfl, h.2.2⟩

theorem Abs.taken {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc t r : ℕ}
    {ρ : SymRegs} {v : UInt64} (h : Abs st pc ρ) (hi : C[pc]? = some (some (r, true), .bra t))
    (hr : look ρ r = some v) (hv : v ≠ 0) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' t ρ := by
  refine ⟨_, .ofSeg (PtxSeg.braTaken (tgt := t) h.1 (by rw [hC, h.2.1]; exact hi) ?_), h.1, rfl, h.2.2⟩
  have hn : v.toNat ≠ 0 := fun h0 => hv (UInt64.toNat_inj.mp h0)
  simp [Guard.eval, TState.val, h.2.2 _ _ hr, hn]

theorem Abs.fall {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc t r : ℕ}
    {ρ : SymRegs} (h : Abs st pc ρ) (hi : C[pc]? = some (some (r, true), .bra t))
    (hr : look ρ r = some 0) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (pc + 1) ρ := by
  refine ⟨_, .ofSeg (PtxSeg.braFall h.1 (by rw [hC, h.2.1]; exact hi) ?_), h.1,
    congrArg (· + 1) h.2.1, h.2.2⟩
  simp [Guard.eval, TState.val, h.2.2 _ _ hr]

/-- Loop latch `@r bra t` with `r = (a < b)`. -/
theorem Abs.latch {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc t r : ℕ}
    {ρ : SymRegs} {p : Prop} [Decidable p] (h : Abs st pc ρ)
    (hi : C[pc]? = some (some (r, true), .bra t))
    (hr : look ρ r = some (if p then 1 else 0)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (if p then t else pc + 1) ρ := by
  by_cases hp : p
  · rw [ite_eq_left hp] at hr ⊢; exact h.taken hC hi hr (by decide)
  · rw [ite_eq_right hp] at hr ⊢; exact h.fall hC hi hr

theorem Abs.store {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc : ℕ}
    {ρ : SymRegs} {a b : Src ℕ} {x v : UInt64} (k : ℕ) (h : Abs st pc ρ)
    (hi : C[pc]? = some (none, .st .weak (.sp .global) 8 a [b]))
    (ha : symSrc ρ a = some x) (hb : symSrc ρ b = some v) (hw : WrG P WL x k) :
    ∃ st', Reach P WL st st' [(k, v)] ∧ Abs st' (pc + 1) ρ := by
  have hc : (P.env default).code[st.pc]? = some (none, .st .weak (.sp .global) 8 a [b]) := by
    rw [hC, h.2.1]; exact hi
  have ha' := symSrc_sound (P := P) h ha
  have hb' := symSrc_sound (P := P) h hb
  refine ⟨st.adv, ⟨(PtxSeg.stHeap64 (numOut := 1) (writeLocs := WL) h.1 hc ha' hb' hw.1 (by decide) hw.2).weakenWritten
    (fun l ⟨j, hj, hl⟩ => ⟨(k, v), List.mem_singleton.mpr rfl, j, hj, hl⟩), ?_⟩,
    h.1, congrArg (· + 1) h.2.1, h.2.2⟩
  intro kv hkv j hj
  obtain rfl := List.mem_singleton.mp hkv
  have := PtxSeg.stHeap64_hasWrite (numOut := 1) (writeLocs := WL) v.toNat_lt h.1 hc ha' hb' hw.1 (by decide) hw.2 j hj
  rwa [UInt64.ofNat_toNat] at this

/-- Remainder block whose 27 temporaries are the consecutive registers `b, …, b + 26`. -/
def remRegs (u0 u1 d v s b : ℕ) (swapLo swapHi : Bool) : RemPtxRegs :=
  { rU0 := u0, rU1 := u1, rD := d, rV := v, rS := s,
    t0 := b, t1 := b + 1, t2 := b + 2, t3 := b + 3, t4 := b + 4, t5 := b + 5, t6 := b + 6,
    t7 := b + 7, t8 := b + 8, t9 := b + 9, t10 := b + 10, t11 := b + 11, t12 := b + 12,
    t13 := b + 13, t14 := b + 14, t15 := b + 15, t16 := b + 16, t17 := b + 17, t18 := b + 18,
    t19 := b + 19, t20 := b + 20, t21 := b + 21, t22 := b + 22, t23 := b + 23, t24 := b + 24,
    t25 := b + 25, t26 := b + 26, swapSumLo := swapLo, swapQHi1 := swapHi }

private theorem written_remRegs {u0 u1 d v s b : ℕ} {f g : Bool} {r : ℕ} (h : r < b) :
    r ∉ (remRegs u0 u1 d v s b f g).written := by
  simp only [remRegs, RemPtxRegs.written, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- All registers of `ρ` lie below `b`. -/
def below (b : ℕ) (ρ : SymRegs) : Bool := ρ.all fun kv => Nat.blt kv.1 b

private theorem below_look {b : ℕ} : ∀ {ρ : SymRegs}, below b ρ = true →
    ∀ {r : ℕ} {v : UInt64}, look ρ r = some v → r < b
  | [], _, _, _, h => by cases h
  | (a, x) :: t, hb, r, v, h => by
    simp only [below, List.all_cons, Bool.and_eq_true] at hb
    unfold look at h
    cases hc : Nat.beq a r <;> rw [hc] at h
    · exact below_look (ρ := t) hb.2 h
    · obtain rfl := Nat.eq_of_beq_eq_true hc
      exact Nat.le_of_ble_eq_true hb.1

/-- **Remainder block**: `rem_u128_norm` in one step. -/
theorem Abs.rem {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc : ℕ}
    {ρ : SymRegs} {u0 u1 d v s : UInt64} (r0 r1 rd rv rs b : ℕ) (f g : Bool)
    (h : Abs st pc ρ)
    (hval : (remRegs r0 r1 rd rv rs b f g).valid = true)
    (hcode : (C.drop pc).take 27 = (remRegs r0 r1 rd rv rs b f g).instrs)
    (hb : below b ρ = true)
    (h0 : look ρ r0 = some u0) (h1 : look ρ r1 = some u1) (hd : look ρ rd = some d)
    (hv : look ρ rv = some v) (hs : look ρ rs = some (s &&& 63)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (pc + 27) ((b + 26, remU128NormLimb u1 u0 s d v) :: ρ) := by
  have hbody : ∀ i (hi : i < 27), (P.env default).code[pc + i]? =
      some ((remRegs r0 r1 rd rv rs b f g).instrs[i]'(by simp [RemPtxRegs.instrs]; exact hi)) := by
    intro i hi
    have hlen : i < (remRegs r0 r1 rd rv rs b f g).instrs.length := by
      simp [RemPtxRegs.instrs]; exact hi
    rw [← List.getElem?_eq_getElem hlen, ← hcode, hC, List.getElem?_take_of_lt hi, List.getElem?_drop]
  refine ⟨_, .ofSeg (PtxSeg.remU128Norm _ hval hbody h.1 h.2.1 (h.2.2 _ _ h0) (h.2.2 _ _ h1)
    (h.2.2 _ _ hd) (h.2.2 _ _ hv) (h.2.2 _ _ hs)), ?_, ?_, ?_⟩
  · rw [RemPtxRegs.endState_fault]; exact h.1
  · rw [RemPtxRegs.endState_pc, h.2.1]
  · intro r x hx
    unfold look at hx
    cases hc : Nat.beq (b + 26) r <;> rw [hc] at hx
    · rw [RemPtxRegs.endState_reg_other _ _ _ _ _ _ _ (written_remRegs (below_look hb hx))]
      exact h.2.2 r x hx
    · obtain rfl := Nat.eq_of_beq_eq_true hc
      cases hx
      exact RemPtxRegs.endState_out (remRegs r0 r1 rd rv rs b f g) u1 u0 s d v st

/-- **Remainder block**, arbitrary temporaries: `ρ` must not list a register the block writes. -/
theorem Abs.remOf {C : List PInstr} (hC : (P.env default).code = C) {st : TState Reg} {pc : ℕ}
    {ρ : SymRegs} {u0 u1 d v s : UInt64} (R : RemPtxRegs) (h : Abs st pc ρ) (hval : R.valid = true)
    (hcode : (C.drop pc).take 27 = R.instrs) (hb : ∀ kv ∈ ρ, kv.1 ∉ R.written)
    (h0 : look ρ R.rU0 = some u0) (h1 : look ρ R.rU1 = some u1) (hd : look ρ R.rD = some d)
    (hv : look ρ R.rV = some v) (hs : look ρ R.rS = some (s &&& 63)) :
    ∃ st', Reach P WL st st' [] ∧ Abs st' (pc + 27) ((R.t26, remU128NormLimb u1 u0 s d v) :: ρ) := by
  have hmem : ∀ {ρ : SymRegs} {r : ℕ} {x : UInt64}, look ρ r = some x → ∃ kv ∈ ρ, kv.1 = r := by
    intro ρ
    induction ρ with
    | nil => intro r x h; cases h
    | cons kv t ih =>
      obtain ⟨a, y⟩ := kv
      intro r x h
      unfold look at h
      cases hc : Nat.beq a r <;> rw [hc] at h
      · obtain ⟨kv, hkv, he⟩ := ih h
        exact ⟨kv, List.mem_cons_of_mem _ hkv, he⟩
      · exact ⟨(a, y), List.mem_cons_self, Nat.eq_of_beq_eq_true hc⟩
  have hbody : ∀ i (hi : i < 27), (P.env default).code[pc + i]? =
      some (R.instrs[i]'(by simp [RemPtxRegs.instrs]; exact hi)) := by
    intro i hi
    have hlen : i < R.instrs.length := by simp [RemPtxRegs.instrs]; exact hi
    rw [← List.getElem?_eq_getElem hlen, ← hcode, hC, List.getElem?_take_of_lt hi, List.getElem?_drop]
  refine ⟨_, .ofSeg (PtxSeg.remU128Norm _ hval hbody h.1 h.2.1 (h.2.2 _ _ h0) (h.2.2 _ _ h1)
    (h.2.2 _ _ hd) (h.2.2 _ _ hv) (h.2.2 _ _ hs)), ?_, ?_, ?_⟩
  · rw [RemPtxRegs.endState_fault]; exact h.1
  · rw [RemPtxRegs.endState_pc, h.2.1]
  · intro r x hx
    unfold look at hx
    cases hc : Nat.beq R.t26 r <;> rw [hc] at hx
    · obtain ⟨kv, hkv, rfl⟩ := hmem hx
      rw [RemPtxRegs.endState_reg_other _ _ _ _ _ _ _ (hb kv hkv)]
      exact h.2.2 _ x hx
    · obtain rfl := Nat.eq_of_beq_eq_true hc
      cases hx
      exact RemPtxRegs.endState_out R u1 u0 s d v st

end Machine

/-! ## 6. Pointer arithmetic -/

theorem ptr_step (x : UInt64) (k : ℕ) :
    x + UInt64.ofNat (8 * k) + UInt64.ofNat 8 = x + UInt64.ofNat (8 * (k + 1)) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.mul_succ]

theorem idx_step (k : ℕ) : UInt64.ofNat k + UInt64.ofNat 1 = UInt64.ofNat (k + 1) :=
  (UInt64.ofNat_add k 1).symm

/-- Adding `2 ^ 64 - 8` steps a pointer back by one word. -/
theorem ptr_back (x : UInt64) (k : ℕ) :
    x + UInt64.ofNat (8 * (k + 1)) + UInt64.ofNat 18446744073709551608 = x + UInt64.ofNat (8 * k) := by
  have h : UInt64.ofNat 8 + UInt64.ofNat 18446744073709551608 = 0 := by decide
  rw [← ptr_step, UInt64.add_assoc, h, UInt64.add_zero]

theorem ofNat_lt_iff {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat ↔ a < b := by
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem low32_and63 (s : UInt64) : low32 (s &&& 63) = s &&& 63 := by
  have hlt : (s &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [low32, Nat.mod_eq_of_lt (by omega), UInt64.ofNat_toNat]

theorem ite_ne_zero_selp (p : Prop) [Decidable p] (x y : UInt64) :
    (if (if p then (1 : UInt64) else 0) = 0 then y else x) = if p then x else y := by
  by_cases hp : p <;> simp [hp]

theorem ofNat_mul_toNat (x y : UInt64) : UInt64.ofNat (x.toNat * y.toNat) = x * y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_mul]

end PtxSym
