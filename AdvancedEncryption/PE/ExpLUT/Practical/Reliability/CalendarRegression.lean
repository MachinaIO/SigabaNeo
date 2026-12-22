import PE.ExpLUT.Practical.Reliability.CalendarTape

/-! Disjoint counter fields and permutation of the indexed regression fixtures. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

/-- Layout used only by the deterministic regression store. It keeps the
first column attempts and all extension words at the same test indices as
the single-attempt run. Public tape addresses always stay row-major. -/
def permute (r a : ℕ) :=
  if a < E then a
  else if columnEnd r ≤ a then E + C + (a - columnEnd r)
  else
    let block := (a-E) / B
    let row := block/r
    let t := block-row*r
    let first := if t = 0 then E else 5*E+C+(t-1)*C
    first + row*B + (a-E)%B

def sorted {r} : Addresses r → ℕ
  | .inl (c,i) => if c.val = 0 then i.val else c.val*E+C+i.val
  | .inr (row,t,j) =>
    (if t.val = 0 then E else 5*E+t.val*C) + row.val*B + j.val

theorem permute_address {r : ℕ} (a : Addresses r) :
    permute r (address a) = sorted a := by
  rcases a with ⟨c,i⟩|⟨row,t,j⟩
  · rw [address,sorted,candidateStart]
    by_cases h : c.val = 0
    · rw [ite_eq_left h,ite_eq_left h,zero_add,permute,ite_eq_left i.isLt]
    · rw [ite_eq_right h,ite_eq_right h]
      have hl : columnEnd r ≤ columnEnd r + (c.val-1)*E + i.val := by omega
      have hu : E ≤ columnEnd r := Nat.le_add_right _ _
      rw [permute,ite_eq_right (not_lt.mpr (hu.trans hl)),ite_eq_left hl]
      unfold E at *
      omega
  · obtain ⟨lower,upper⟩ := inside row t j
    rw [address,sorted,permute,ite_eq_right (not_lt.mpr lower),
      ite_eq_right (not_le.mpr upper)]
    have he : columnBase r row.val t.val + j.val - E =
        (row.val*r+t.val)*B + j.val := by unfold columnBase; omega
    have div : ((row.val*r+t.val)*B + j.val) / B = row.val*r+t.val := by
      rw [mul_comm _ B,Nat.mul_add_div (by decide : 0 < B), Nat.div_eq_of_lt j.isLt,add_zero]
    have md : ((row.val*r+t.val)*B + j.val) % B = j.val :=
      Nat.mul_add_mod_of_lt j.isLt
    have hi : (row.val*r+t.val) / r = row.val := by
      rw [mul_comm _ r,Nat.mul_add_div (Nat.zero_lt_of_lt t.isLt),Nat.div_eq_of_lt t.isLt,add_zero]
    simp only [he,div,md,hi,Nat.add_sub_cancel_left]
    unfold C B E
    split <;> omega

theorem sorted_bound {r} (hr : 0 < r) (a : Addresses r) : sorted a < keyWords r := by
  rcases a with ⟨c,i⟩|⟨row,t,j⟩
  · simp only [sorted,keyWords,columnEnd,C,E,B]
    unfold E at *
    split
    · omega
    · omega
  · simp only [sorted,keyWords,columnEnd,C,E,B]
    unfold B at *
    split <;> omega

theorem sorted_injective {r : ℕ} : Function.Injective (sorted (r := r)) := by
  rintro (⟨a,i⟩|⟨u,t,j⟩) (⟨b,k⟩|⟨v,w,l⟩) h <;>
    simp only [sorted,E,C,B] at h
  · unfold E at *
    split_ifs at h <;> congr 2 <;> apply Fin.ext <;> omega
  · unfold E B at *
    split_ifs at h <;> omega
  · unfold E B at *
    split_ifs at h <;> omega
  · unfold B at *
    have he : u.val = v.val ∧ t.val = w.val ∧ j.val = l.val := by split_ifs at h <;> omega
    rw [Fin.ext he.1,Fin.ext he.2.1,Fin.ext he.2.2]

/-- The driver supports 23 and 64 whole-column attempts. -/
def permutation (r : ℕ) (hr : 0 < r) : Equiv.Perm (Fin (keyWords r)) :=
  Equiv.ofBijective (fun x => ⟨permute r x.val, by
    obtain ⟨a,rfl⟩ := (index r).surjective x
    change permute r (address a) < keyWords r
    rw [permute_address]
    exact sorted_bound hr a⟩) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_,rfl⟩
      intro x y h
      obtain ⟨a,rfl⟩ := (index r).surjective x
      obtain ⟨b,rfl⟩ := (index r).surjective y
      have he : permute r (address a) = permute r (address b) := congrArg Fin.val h
      rw [permute_address,permute_address] at he
      rw [sorted_injective he])

/-- Stage, high address, invocation and low address are disjoint fields.
This concerns address reuse, with no randomness claim for a test vector. -/
def pack (s id x : ℕ) := s * 2^62 + x / 2^46 * 2^60 + id * 2^46 + x % 2^46

theorem pack_injective (s s' : Fin 3) (id id' : Fin (2^14)) (x x' : Fin (2^48))
    (h : pack s id x = pack s' id' x') : s = s' ∧ id = id' ∧ x = x' := by
  unfold pack at h
  have hh : s.val = s'.val ∧ id.val = id'.val ∧ x.val = x'.val := by omega
  exact ⟨Fin.ext hh.1,Fin.ext hh.2.1,Fin.ext hh.2.2⟩

theorem pack_bound (s : Fin 3) (id : Fin (2^14)) (x : Fin (2^48)) :
    pack s id x < 2^64 := by unfold pack; omega

theorem regression_limits (r : ℕ) (hr : r = 23 ∨ r = 64) :
    keyWords r ≤ 2^48 ∧ E + C ≤ 2^46 ∧ 5*E + C ≤ 2^46 := by
  rcases hr with rfl | rfl <;> decide +kernel

/-- This is the shift, mask and OR expression at the host and device
boundary. The result below also shows that no significant bit is lost in
the 64-bit representation. -/
def counter (s id x : ℕ) :=
  (s <<< 62 ||| id <<< 46) ||| ((x >>> 46) <<< 60) ||| (x &&& (2^46-1))

theorem literal_fields (s : Fin 3) (id : Fin (2^14)) (x : Fin (2^48)) :
    counter s id x = pack s id x := by
  have low : x.val % 2^46 < 2^46 := Nat.mod_lt _ (by decide)
  have mid : id.val <<< 46 + x.val % 2^46 < 2^60 := by
    rw [Nat.shiftLeft_eq]; omega
  have high : (x.val >>> 46) <<< 60 + (id.val <<< 46 + x.val % 2^46) < 2^62 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.shiftLeft_eq]; omega
  unfold counter pack
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_assoc (s.val <<< 62),
    Nat.or_comm (id.val <<< 46),Nat.or_assoc,Nat.or_assoc,
    ← Nat.shiftLeft_add_eq_or_of_lt low, ← Nat.shiftLeft_add_eq_or_of_lt mid,
    ← Nat.shiftLeft_add_eq_or_of_lt high]
  simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,add_assoc]

theorem key_no_alias (r : ℕ) (hr : r = 23 ∨ r = 64)
    (id id' : Fin (2^14)) (x x' : Fin (keyWords r))
    (h : counter 1 id (permute r x) = counter 1 id' (permute r x')) :
    id = id' ∧ x = x' := by
  have hr' : 0 < r := by omega
  let f : Fin (keyWords r) → Fin (2^48) :=
    fun i => ⟨permutation r hr' i, (permutation r hr' i).isLt.trans_le (regression_limits r hr).1⟩
  change counter (1 : Fin 3) id (f x) = counter (1 : Fin 3) id' (f x') at h
  rw [literal_fields,literal_fields] at h
  have h' := pack_injective 1 1 id id' (f x) (f x') h
  have hx := congrArg Fin.val h'.2.2
  exact ⟨h'.2.1,(permutation r hr').injective (Fin.ext hx)⟩

#print axioms literal_fields
#print axioms key_no_alias

#print axioms permute_address
#print axioms permutation
#print axioms pack_injective
#print axioms pack_bound
end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
