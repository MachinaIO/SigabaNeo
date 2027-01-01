import SigabaNeoStd.Circuit.RingOps.Direct.Ports

/-! Centered magnitude and the decoder's exact threshold, including
a missing constant coefficient and the two degenerate word widths. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k n i : Nat} {x : Bus} {a : Z k}

theorem top_bit {v : Nat} (hk : 0 < k) (hv : v < 2^k) :
    v.testBit (k-1) = decide (2^(k-1) ≤ v) := by
  by_cases h : 2^(k-1) ≤ v
  · have e : 2^k = 2^(k-1)*2 := by rw [← Nat.pow_succ,show (k-1).succ=k by omega]
    have r : v-2^(k-1) < 2^(k-1) := by omega
    have t := Nat.testBit_two_pow_add_eq (v-2^(k-1)) (k-1)
    rw [Nat.add_sub_of_le h,Nat.testBit_lt_two_pow r] at t
    rw [t,decide_eq_true h];rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h),decide_eq_false h]

theorem centered (hk : 0 < k) (a : Z k) :
    (if a.val.testBit (k-1) then -a else a).val = zabs a := by
  have := nz hk
  have h := ZMod.val_lt a
  have e : Q k = 2^(k-1)*2-1 := by
    unfold Q
    rw [← Nat.pow_succ,show (k-1).succ=k by omega]
  have hp := Nat.two_pow_pos (k-1)
  rw [top_bit hk (h.trans (width k)),zabs,ZMod.valMinAbs_def_pos]
  split_ifs with h1 h2
  · simp only [decide_eq_true_eq] at h1
    omega
  · rw [ZMod.neg_val']
    simp only [decide_eq_true_eq] at h1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · omega
  · simp only [decide_eq_true_eq] at h1
    omega

theorem mag_bit (h : Raw x 0 a) (hi : i < k) :
    (magnitude k).run x i = (zabs a).testBit i := by
  have hk := Nat.zero_lt_of_lt hi
  have hc := canon_at h
  let y := (canon k).run x
  have ha : At (append 1 ((wire (k-1)).run y) y) 1 a :=
    hc.map (by intro j hj;rw [append_right,Nat.zero_add])
  have e := (signed_at ha).bit i hi
  dsimp only [y] at e
  rw [append_left (by decide : 0 < 1),wire_at,Nat.add_zero,hc.bit _ (by omega : k-1<k),
    centered hk] at e
  rw [magnitude,seq_run,seq_run,pair_run,wire_id]
  exact e

theorem mag_bound (hk : 0 < k) (a : Z k) : zabs a < 2^(k-1) := by
  have := nz hk
  have h := ZMod.natAbs_valMinAbs_le a
  have e : Q k = 2^(k-1)*2-1 := by
    unfold Q
    rw [← Nat.pow_succ, show (k-1).succ = k by omega]
  have hp := Nat.two_pow_pos (k-1)
  unfold zabs
  omega

theorem mag_lt (hk : 0 < k) (a : Z k) : zabs a < 2^k :=
  (mag_bound hk a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem decode_at (h : Raw x 0 a) :
    (Block.decode k).run x 0 = decodeZMod (Q k) a := by
  rw [Block.decode,decodeZMod]
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl,constant_run,decide_eq_true (by change (0 : Int) ≤ _;exact mul_nonneg (by decide) (abs_nonneg _))]
    rfl
  rw [ite_eq_right hk,inv_bit,binary_run]
  have hp := Nat.pos_of_ne_zero hk
  have hw : 2^(k-2) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [lt_bit _ (mag_lt hp a) hw (by
    intro j hj
    rw [append_left hj,mag_bit h hj]) (by
    intro j hj
    rw [append_right,Nat.testBit_two_pow,wires_run,Function.comp_apply]
    simp [Pin.read,eq_comm])]
  have test (d : Nat) : (!decide (d < 2^(k-2))) = decide ((Q k : Int) ≤ 4*(d : Int)) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases h1 : k = 1
    · subst k;norm_num [Q];omega
    have he : 2^k = 2^(k-2)*4 := by
      rw [show 4 = 2^(2:Nat) by decide,← pow_add,Nat.sub_add_cancel (by omega)]
    have := Nat.two_pow_pos (k-2)
    unfold Q at *
    omega
  rw [test,zabs,Int.natCast_natAbs]

theorem single_bit (x : Bus) :
    bits 1 (fun i => x (0+0*1+i)) = (x 0).toNat := by simp [bits]

theorem kernel_Decode : HasKernel Decode 2 := by
  intro ps hl
  match ps,hl with
  | [n,k],_ =>
    refine ⟨⟨Block.decode k,none⟩,rfl,?_⟩
    intro xs cs hx hc
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : u.length = n ∧ ∀ a ∈ u, a < 2^k := hx.2 _ List.mem_cons_self
    have hz : cs = [] := List.eq_nil_of_length_eq_zero hc
    subst cs
    let x := portIn n k u (stream [])
    have hi : Raw x 0 (u.getD 0 0 : Z k) := by
      by_cases h : n = 0
      · subst n
        have e := List.eq_nil_of_length_eq_zero hu.1
        refine ⟨0,by positivity,?_,by simp [e]⟩
        intro i _
        simp [x,portIn,append,stream,List.getD]
      · simpa only [Nat.zero_mul] using raw_in hu.2 (stream []) (Nat.pos_of_ne_zero h)
    change some [[bits 1 (fun i => (Block.decode k).run x (0+0*1+i))]] =
      some [[(decodeZMod (Q k) (u.getD 0 0 : Z k)).toNat]]
    rw [single_bit,decode_at hi]

end SigabaNeo.Circuit.Direct.Kernels
