import PE.ExpLUT.Practical.Proofs
import PE.ExpLUT.Practical.SlotsNTT
import PE.ExpLUT.Practical.Decompress
import PE.ExpLUT.Practical.RnsGadget
import Mathlib.FieldTheory.Finite.Basic

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev N := 32768
def basis := calendar.qPrimes ++ calendar.pPrimes
def Valid (m : ℕ) := m ∈ basis

theorem valid_all : ∀ m ∈ basis, 2^21 < m ∧ m < 2^24 ∧ m%65536 = 1 := by
  decide +kernel

theorem decreasing : basis.Pairwise (· > ·) := by decide +kernel

theorem prime (h : Valid m) : m.Prime :=
  (calendar_algOK.2.1.2.2.2.2.2.2 m h).1

theorem limits (h : Valid m) : 2^21 < m ∧ m < 2^24 := by
  have e := valid_all _ h
  exact ⟨e.1,e.2.1⟩

theorem pos (h : Valid m) : 0 < m := (prime h).pos

theorem odd (h : Valid m) : Odd m :=
  (prime h).odd_of_ne_two (by have := limits h; omega)

theorem coprime (h : Valid m) (g : Valid n) (e : m ≠ n) : m.Coprime n :=
  (Nat.coprime_primes (prime h) (prime g)).mpr e

theorem q_valid (h : m ∈ calendar.qPrimes) : Valid m := List.mem_append_left _ h
theorem p_valid (h : m ∈ calendar.pPrimes) : Valid m := List.mem_append_right _ h

theorem odd_p : Odd calendar.p := by exact ⟨calendar.p/2,by decide +kernel⟩
theorem odd_q : Odd calendar.q := by exact ⟨calendar.q/2,by decide +kernel⟩

theorem big_pos : 0 < calendar.Q := by decide +kernel

theorem q_dvd (h : m ∈ calendar.qPrimes) : m ∣ calendar.q := List.dvd_prod h
theorem big_dvd (h : Valid m) : m ∣ calendar.Q := by
  rcases List.mem_append.mp h with e|e
  · exact dvd_mul_of_dvd_right (q_dvd e) _
  · exact dvd_mul_of_dvd_left (List.dvd_prod e) _

theorem split_lt : ∀ m ∈ calendar.qPrimes, ∀ n ∈ calendar.pPrimes, n < m := by decide +kernel

structure Rep (m v : ℕ) (z : ZMod m) : Prop where
  fit : v < m
  eq : (v : ZMod m) = z

variable {x y : ZMod m}

theorem Rep.val (h : Rep m a x) : x.val = a := by
  let : NeZero m := ⟨by have := h.fit;omega⟩
  rw [← h.eq,ZMod.val_natCast_of_lt h.fit]

theorem ofVal (h : Valid m) (x : ZMod m) : Rep m x.val x := by
  let : NeZero m := ⟨(pos h).ne'⟩
  exact ⟨ZMod.val_lt _,ZMod.natCast_zmod_val _⟩

def cut (m x : ℕ) := if m ≤ x then x-m else x

theorem cut_eq (h : a < 2*m) : cut m a = a%m := by
  unfold cut
  split
  · rename_i e
    conv_rhs => rw [Nat.mod_eq_sub_mod e,Nat.mod_eq_of_lt (show a-m<m by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem reduced (hm : Valid m) (h : a < 2*m) : Rep m (cut m a) (a : ZMod m) := by
  rw [cut_eq h]
  exact ⟨Nat.mod_lt _ (pos hm),ZMod.natCast_mod _ _⟩

def plus (m a b : ℕ) := cut m (a+b)
def minus (m a b : ℕ) := cut m (a+m-b)

theorem Rep.plus (h : Rep m a x) (g : Rep m b y) (hm : Valid m) :
    Rep m (PackedRing.plus m a b) (x+y) := by
  rw [← h.eq,← g.eq,← Nat.cast_add]
  exact reduced hm (by have := h.fit; have := g.fit;omega)

theorem Rep.minus (h : Rep m a x) (g : Rep m b y) (hm : Valid m) :
    Rep m (PackedRing.minus m a b) (x-y) := by
  have ha := h.fit
  have hb := g.fit
  have e := reduced hm (show a+m-b < 2*m by omega)
  rw [Nat.cast_sub (by omega : b ≤ a+m),Nat.cast_add,ZMod.natCast_self,add_zero,h.eq,g.eq] at e
  exact e

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
