import PE.ExpLUT.Direct.Magnitude

/-! The small-box test inspects the centered absolute value of every
input coefficient. A public threshold above the possible range accepts all. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

open InBoxTM
open SigabaNeo.Tape (bitsVal bitsVal_lt)
variable {k n i j b c : Nat} {a : Z k} {x : Bus}

private theorem threshold (b c : Nat) (hi : i < k) :
    (bitsVal (tw b c k)).testBit i = decide (c < b-1 ∧ i < b-1 ∧ i ≠ c) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tw,bitsVal,length_tw]
    have h := bitsVal_lt (tw b c k)
    rw [length_tw] at h
    by_cases he : i = k
    · subst i
      cases hbit : tbit b c k
      · simp only [Bool.toNat_false,Nat.zero_mul,Nat.zero_add,Nat.testBit_lt_two_pow h]
        simpa [tbit,and_assoc] using hbit.symm
      · simp only [Bool.toNat_true,Nat.one_mul,Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow h,Bool.not_false]
        simpa [tbit,and_assoc] using hbit.symm
    · have hlt : i < k := by omega
      cases tbit b c k <;> simp [Nat.testBit_two_pow_add_gt hlt,ih hlt]

private theorem compare (b c : Nat) (h : Raw x 0 a) :
    let bound := wires fun i => .lit (c < b-1 ∧ i < b-1 ∧ i ≠ c)
    (inv (binary k (Block.lt k) bound (magnitude k))).run x 0 = inBoxCoef k b c a := by
  dsimp only
  rw [inv_bit,binary_run]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    obtain ⟨u,hu,_,rfl⟩ := h
    have he : u = 0 := by simpa using hu
    rw [lt_bit _ (by decide : 0 < 2^0) (by decide : 0 < 2^0)
      (by intro i hi;omega) (by intro i hi;omega)]
    simp [he,inBoxCoef,zabs_zero]
  have ht := bitsVal_lt (tw b c k)
  rw [length_tw] at ht
  rw [lt_bit _ ht (mag_lt hk a) (by
    intro i hi
    rw [append_left hi,threshold b c hi]
    rfl) (by intro i hi;rw [append_right,mag_bit h hi])]
  exact (le_T_iff b c k _ (mag_bound hk a) hk).symm

private theorem always (h : b-1 > k ∧ c < b-1) (raw : Raw x 0 a) :
    inBoxCoef k b c a = true := by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    obtain ⟨u,hu,_,rfl⟩ := raw
    simp [show u=0 by simpa using hu,inBoxCoef,zabs_zero]
  have h1 := mag_bound hk a
  have h2 : 2^(k-1) ≤ 2^(b-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^c ≤ 2^(b-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2^(b-1) = 2^(b-2)*2 := by rw [← Nat.pow_succ,show (b-2).succ=b-1 by omega]
  exact decide_eq_true (by omega : zabs a ≤ 2^(b-1)-1-2^c)

theorem inBox_at (b c : Nat) (u : List Nat) (tail : Bus) (hl : u.length = n)
    (hu : ∀ v ∈ u, v < 2^k) :
    (inBox n k b c).run (portIn n k u tail) 0 =
      u.all (fun v => inBoxCoef k b c (v : Z k)) := by
  subst n
  let x := portIn u.length k u tail
  have input (j : Nat) (hj : j < u.length) :
      Raw (Pin.read x ∘ pins (j*k)) 0 (u[j] : Z k) := by
    have e := raw_in hu tail hj
    simp only [List.getD,List.getElem?_eq_getElem hj,Option.getD_some] at e
    exact e.map (by intro i hi;rw [pin_read,Nat.zero_add])
  rw [inBox]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  split
  · rename_i h
    refine iff_of_true rfl ?_
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    exact always h (input j hj)
  rw [seq_run,all_iff]
  constructor
  · intro hh v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    have e := hh j hj
    rw [batch_one _ _ _ hj] at e
    exact (compare b c (input j hj)).symm.trans e
  · intro hh j hj
    rw [batch_one _ _ _ hj]
    exact (compare b c (input j hj)).trans (hh _ (List.getElem_mem hj))

theorem kernel_InBox : HasKernel InBox 5 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,b,c],_ =>
    refine ⟨⟨inBox (m*n) k b c,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : u.length = m*n ∧ ∀ a ∈ u, a < 2^k := hx.2 _ List.mem_cons_self
    let x := portIn (m*n) k u (stream cs)
    change some [[bits 1 (fun i => (inBox (m*n) k b c).run x (0+0*1+i))]] =
      some [[((fit (m*n) u).all (fun v => inBoxCoef k b c (v : Z k))).toNat]]
    unfold x
    rw [single_bit,inBox_at b c u _ hu.1 hu.2,fit_of_length hu.1]

end AdvancedCryptography.ExpLUT.Arch.NAND
