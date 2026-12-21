import PE.ExpLUT.Practical.PackedRing.Transform
import PE.ExpLUT.Practical.PackedRing.Multiply

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def source (s k : ℕ) :=
  let j := rev 64 s >>> 49
  rev 64 (((2*j+1)*k) >>> 1) >>> 49

theorem brev64 (s : ℕ) : rev 64 s >>> 49 = rev 15 (s%N) := by
  rw [Nat.shiftRight_eq_div_pow]
  have he := rev_append 49 15 (s/2^15) (Nat.mod_lt s (by decide : 0 < 2^15))
  rw [add_comm _ (s%_),Nat.mod_add_div] at he
  rw [show 64=49+15 by rfl,he,Nat.mul_add_div (by decide),Nat.div_eq_of_lt (rev_bound _ _),add_zero]
  rfl

theorem source_eq (s k : ℕ) : source s k = sourceSlot s N k := by
  simp only [source,sourceSlot,reverse_slot,brev64]
  rw [Nat.shiftRight_eq_div_pow]
  rw [show N=2^15 by rfl,rev_mod 15 s,show ∀ x : ℕ, x / 2^1 % 2^15 = x % (2*2^15) / 2 by
    intro x;omega]

theorem source_bound (_hs : i < N) (hk : k < 2*N) :
    source i k < N ∧ (2*(rev 64 i >>> 49)+1)*k < 2^32 := by
  rw [source_eq,brev64]
  have hb := rev_bound 15 (i%N)
  unfold N at *
  exact ⟨reverseBits_lt (e := 15) rfl _,by nlinarith⟩

def slotMul (m : ℕ) (x y : Row) : Row := fun i => mul32 m (x i) (y i)
def slotAut (k : ℕ) (x : Row) : Row := fun i => x (source i k)
def product (m : ℕ) (x y : Row) := backward m (slotMul m (forward m x) (forward m y))
def auto (m k : ℕ) (x : Row) := backward m (slotAut k (forward m x))

variable {x y : Row} {A B : PolyM m}

theorem Slots.mul (hx : Slots m x A) (hy : Slots m y B) (h : Valid m) :
    Slots m (slotMul m x y) (negacyclicMul A B) := by
  intro i;rw [ntt_mul h];exact (hx i).times (hy i) h

theorem Slots.aut (hx : Slots m x A) (h : Valid m) (hk : Odd k) :
    Slots m (slotAut k x) (autCoeffs N k A) := by
  intro i
  rw [slotAut,source_eq,ntt_automorphism (n := N) (e := 15) rfl hk _ (primitive h)]
  exact hx (slotMap (e := 15) rfl k i)

theorem Coeff.mul (hx : Coeff m x A) (hy : Coeff m y B) (h : Valid m) :
    Coeff m (product m x y) (negacyclicMul A B) :=
  ((hx.forward h).mul (hy.forward h) h).backward h

theorem Coeff.aut (hx : Coeff m x A) (h : Valid m) (hk : Odd k) :
    Coeff m (auto m k x) (autCoeffs N k A) := ((hx.forward h).aut h hk).backward h

theorem map_aut (f : ZMod n →+* ZMod m) (A : PolyM n) (hk : Odd k) :
    f ∘ autCoeffs N k A = autCoeffs N k (f ∘ A) := by
  have hc : k.Coprime N := coprime_pow_two hk 15
  funext j
  obtain ⟨i,hi⟩ := (autPerm hc).surjective j
  rw [← hi,autPerm_apply,Function.comp_apply,autCoeffs_autPos hc,autCoeffs_autPos hc,
    map_mul,Function.comp_apply]
  simp [autSign,apply_ite f]

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
