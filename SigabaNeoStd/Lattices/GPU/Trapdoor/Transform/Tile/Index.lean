import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Stages

/-! # Indexing the groups of a shared-memory transform -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Tile

set_option maxHeartbeats 1700000


/-- The low `s` bits select a group within a contiguous block. The
next digit selects a coefficient of that group, with radix `a`. -/
def slot (s a g k : ℕ) := 2^s*(a*(g/2^s)+k)+g%2^s
def owner (s a i : ℕ) := 2^s*(i/2^s/a)+i%2^s
def rankIn (s a i : ℕ) := i/2^s%a
def twiddle (l j i : ℕ) := i%2^j * 2^(l-j)

variable {n l j s a i k g : ℕ}

theorem offset (s a g k : ℕ) : slot s a g k = slot s a g 0 + k * 2^s := by
  unfold slot
  ring

theorem slot_div (s a g k : ℕ) : slot s a g k / 2^s = a*(g/2^s)+k := by
  have h : 0 < (2:ℕ)^s := by positivity
  rw [slot,Nat.add_comm,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt (Nat.mod_lt _ h),
    Nat.zero_add]

theorem slot_mod (s a g k : ℕ) : slot s a g k % 2^s = g%2^s := by
  rw [slot,Nat.mul_add_mod,Nat.mod_mod]

theorem owner_slot (hk : k < a) (s g : ℕ) : owner s a (slot s a g k) = g := by
  rw [owner,slot_div,slot_mod,Nat.add_comm _ k,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hk,Nat.zero_add,Nat.div_add_mod]

theorem rank_slot (hk : k < a) (s g : ℕ) : rankIn s a (slot s a g k) = k := by
  rw [rankIn,slot_div,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]

theorem slot_owner (s a i : ℕ) : slot s a (owner s a i) (rankIn s a i) = i := by
  have h : 0 < (2:ℕ)^s := by positivity
  unfold slot owner rankIn
  rw [Nat.mul_add_mod,Nat.mod_mod,Nat.add_comm (2^s*(i/2^s/a)) (i%2^s),
    Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt (Nat.mod_lt _ h),Nat.zero_add,
    Nat.div_add_mod,Nat.div_add_mod]

theorem slot_or (s j g : ℕ) :
    ((g/2^s) <<< (s+j)) ||| (g%2^s) = slot s (2^j) g 0 := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt ((Nat.mod_lt g (by positivity : 0 < (2:ℕ)^s)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right s j))),
    Nat.shiftLeft_eq,pow_add,slot]
  ring

theorem slot_warp (hs : s ≤ 5) (hk : k < 4) (g : ℕ) :
    slot s 4 g k / 128 = g/32 := by
  have e : (2:ℕ)^s * 2^(5-s) = 32 := by rw [← pow_add,Nat.add_sub_of_le hs]; rfl
  rw [show 128 = 2^s*4*2^(5-s) by rw [Nat.mul_right_comm,e],
    ← e,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,slot_div,← Nat.div_div_eq_div_mul]
  congr 1
  omega

/-- A group splits a block into `a` equal chunks of length `2^s`. -/
structure Groups (n s a : ℕ) : Prop where
  pos : 0 < a
  exact : a * 2^s ∣ n

theorem groups (hn : n = 2^l) (h : s+j ≤ l) : Groups n s (2^j) := by
  refine ⟨by positivity,?_⟩
  rw [hn,Nat.mul_comm,← pow_add]
  exact pow_dvd_pow 2 h

theorem Groups.inside (u : Groups n s a) (hg : g < n/a) (hk : k < a) : slot s a g k < n := by
  obtain ⟨ha,b,rfl⟩ := u
  have hs : 0 < (2:ℕ)^s := by positivity
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ ha] at hg
  have lo := (Nat.div_lt_iff_lt_mul hs).mpr (hg.trans_eq (Nat.mul_comm _ _))
  have hi : a*(g/2^s)+k+1 ≤ a*b := by
    have := Nat.mul_le_mul_left a lo
    rw [Nat.mul_succ] at this
    omega
  have le := Nat.mul_le_mul_left (2^s) hi
  rw [Nat.mul_succ,← Nat.mul_assoc (2^s) a,Nat.mul_comm (2^s) a] at le
  exact (Nat.add_lt_add_left (Nat.mod_lt g hs) _).trans_le le

theorem Groups.owner_lt (u : Groups n s a) (hi : i < n) : owner s a i < n/a := by
  obtain ⟨ha,b,rfl⟩ := u
  have hs : 0 < (2:ℕ)^s := by positivity
  have lo : i/2^s/a < b := by
    rw [Nat.div_lt_iff_lt_mul ha,Nat.div_lt_iff_lt_mul hs]
    exact hi.trans_eq (by ring)
  have le := Nat.mul_le_mul_left (2^s) lo
  rw [Nat.mul_succ] at le
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ ha]
  exact (Nat.add_lt_add_left (Nat.mod_lt i hs) _).trans_le le

theorem slot_residue (s a g k : ℕ) :
    slot s a g k % (2^s*a) = 2^s*(k%a)+g%2^s := by
  have ha : a ≠ 0 ∨ a = 0 := ne_or_eq _ _
  rcases ha with ha|rfl
  · have hs : 0 < (2:ℕ)^s := by positivity
    have le := Nat.mul_le_mul_left (2^s) (Nat.mod_lt k (by omega : 0 < a))
    rw [Nat.mul_succ] at le
    have h : 2^s*(k%a)+g%2^s < 2^s*a :=
      (Nat.add_lt_add_left (Nat.mod_lt g hs) _).trans_le le
    rw [slot,← Nat.div_add_mod k a]
    rw [show 2^s*(a*(g/2^s)+(a*(k/a)+k%a))+g%2^s =
      (2^s*a)*(g/2^s+k/a)+(2^s*(k%a)+g%2^s) by ring,
      Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mul_add_mod,Nat.mod_mod]
  · simp [slot]

theorem twiddle_lt (hn : n = 2^l) (h : s+j ≤ l) (ha : 2^j ∣ a)
    (hk : 2*(k%2^j+1) ≤ 2^j) (g : ℕ) :
    twiddle l (s+j) (slot s a g k) < n/2 := by
  have hs : 0 < (2:ℕ)^s := by positivity
  have e : slot s a g k % 2^(s+j) = 2^s*(k%2^j)+g%2^s := by
    obtain ⟨b,rfl⟩ := ha
    rw [pow_add,← Nat.mod_mod_of_dvd _ (Nat.mul_dvd_mul_left (2^s) (dvd_mul_right (2^j) b)),
      slot_residue]
    rw [show 2^s*(k%(2^j*b))+g%2^s = slot s (2^j) (g%2^s) (k%(2^j*b)) by
      rw [slot,Nat.div_eq_of_lt (Nat.mod_lt g hs),Nat.mul_zero,Nat.zero_add,Nat.mod_mod],
      slot_residue,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mod]
  have le := Nat.mul_le_mul_left (2^s) hk
  rw [Nat.mul_left_comm,Nat.mul_succ,← pow_add] at le
  have lt := Nat.mod_lt g hs
  have bound : 2*(2^s*(k%2^j)+g%2^s)+2 ≤ 2^(s+j) := by omega
  have a' := Nat.mul_le_mul_right (2^(l-(s+j))) bound
  rw [Nat.add_mul,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le h,← hn] at a'
  have : 0 < (2:ℕ)^(l-(s+j)) := by positivity
  rw [twiddle,e]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Tile
