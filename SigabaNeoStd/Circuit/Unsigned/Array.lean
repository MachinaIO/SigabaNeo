import SigabaNeoStd.Circuit.Unsigned.Word

/-! Public-length little-endian arrays. Block zero is least significant. -/
namespace SigabaNeo.Fixed.Unsigned

variable {C : Context} {n m w : ℕ}

abbrev U64 (C : Context) := Word C 64

def blockAt (w : ℕ) (x : BitVec n) (i : ℕ) : BitVec w := x.extractLsb' (w*i) w

theorem blockAt_toNat (x : BitVec n) (i : ℕ) :
    (blockAt w x i).toNat = x.toNat / 2^(w*i) % 2^w := by
  rw [blockAt,BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

def pack (n : ℕ) (f : ℕ → BitVec w) : BitVec (w*n) :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin (w*n) =>
    (f (i.val/w)).getLsbD (i.val%w))).cast (by simp)

theorem blockAt_pack (f : ℕ → BitVec w) (i : ℕ) (hi : i < n) :
    blockAt w (pack n f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hw : 0 < w := by omega
  have h : w*i+j < w*n :=
    lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left w hi)
  rw [blockAt,BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
    pack,BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,h,Nat.mul_add_div hw,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]

theorem block_ext {x y : BitVec (w*n)}
    (h : ∀ i < n, blockAt w x i = blockAt w y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro hw; simp [hw] at hi)
  have q : i/w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
  have he := congrArg (fun b : BitVec w => b.getLsbD (i%w)) (h _ q)
  simpa [blockAt,BitVec.getLsbD_extractLsb', Nat.mod_lt i hw,Nat.div_add_mod] using he

def wordAt (x : BitVec n) (i : ℕ) : UInt64 := ⟨blockAt 64 x i⟩

theorem wordAt_toNat (x : BitVec n) (i : ℕ) :
    (wordAt x i).toNat = x.toNat / 2^(64*i) % 2^64 := blockAt_toNat _ _

namespace Word

def cast (h : n = m) (a : Word C n) : Word C m := h ▸ a

theorem bits_cast (h : n = m) (a : Word C n) (x : C.Input) :
    (a.cast h).bits x = (a.bits x).cast h := by subst h; rfl

def atWord (a : Word C n) (i : ℕ) : U64 C := a.slice (64*i) 64

def value (a : U64 C) (x : C.Input) : UInt64 := ⟨a.bits x⟩

@[simp] theorem value_atWord (a : Word C n) (i : ℕ) (x : C.Input) :
    (a.atWord i).value x = wordAt (a.bits x) i := by rw [value, atWord, bits_slice]; rfl

def collectBlocks (f : ℕ → Word C w) : (n : ℕ) → Word C (w*n)
  | 0 => constant _ 0
  | k+1 => ((f k).cat (collectBlocks f k)).cast (by rw [Nat.mul_succ,Nat.add_comm])

theorem cast_work (h : n = m) (a : Word C n) :
    (a.cast h).net.schedule.count = a.net.schedule.count := by subst h; rfl

theorem collectBlocks_work (f : ℕ → Word C w) (n : ℕ) :
    (collectBlocks f n).net.schedule.count =
      ∑ i ∈ Finset.range n, (f i).net.schedule.count := by
  induction n with
  | zero => simp [collectBlocks,constant_work]
  | succ n ih =>
    rw [collectBlocks,cast_work,cat_work,ih,Finset.sum_range_succ,Nat.add_comm]

theorem blockAt_collect (f : ℕ → Word C w) (x : C.Input) (i : ℕ) (h : i < n) :
    blockAt w ((collectBlocks f n).bits x) i = (f i).bits x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collectBlocks, bits_cast, bits_cat]
    apply BitVec.eq_of_toNat_eq
    rw [blockAt_toNat, BitVec.toNat_cast, BitVec.toNat_append_eq_mul_add]
    by_cases he : i = n
    · subst i
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ((collectBlocks f n).bits x).isLt,
        Nat.zero_add, Nat.mod_eq_of_lt ((f n).bits x).isLt]
    · have hl : i < n := by omega
      have hi := congrArg BitVec.toNat (ih hl)
      rw [blockAt_toNat] at hi
      rw [← hi, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add]
      have hd : 2 ^ (w*i+w) ∣ 2 ^ (w*n) :=
        pow_dvd_pow _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w hl)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _),
        Nat.zero_add, Nat.mod_mod]

abbrev collect (f : ℕ → U64 C) (n : ℕ) := collectBlocks f n

theorem wordAt_collect (f : ℕ → U64 C) (x : C.Input) (i : ℕ) (h : i < n) :
    wordAt ((collect f n).bits x) i = (f i).value x :=
  UInt64.toBitVec_inj.mp (blockAt_collect f x i h)

end Word
end SigabaNeo.Fixed.Unsigned
