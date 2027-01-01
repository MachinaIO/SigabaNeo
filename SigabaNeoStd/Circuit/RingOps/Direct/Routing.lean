import SigabaNeoStd.Circuit.RingOps.Direct.Ports
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Routing a bit into a coefficient, masking a word array, and rotating
entire blocks by a public offset. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k m i j : Nat}

theorem grouped (m n : Nat) (f : Nat → Nat) : (List.range (m*n)).map f =
    (List.range m).flatMap fun i => (List.range n).map fun j => f (i*n+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,List.map_append,ih,List.range_succ,List.flatMap_append]
    simp [Function.comp_def]

theorem kernel_RotBlocks : HasKernel RotBlocks 5 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,s,neg],_ =>
    refine ⟨⟨rotBlocks m n k s neg,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : u.length = m*n := (hx.2 _ List.mem_cons_self).1
    let x := portIn (m*n) k u (stream cs)
    let y := (rotBlocks m n k s neg).run x
    let r := fun j => (j+m-expOf m s neg%m)%m
    change some [portOut (m*n) k y] = some [(List.range m).flatMap fun j =>
      (((fit (m*n) u).drop (r j*n)).take n).map (· % 2^k)]
    rw [fit_of_length hu,portOut,grouped]
    congr 2
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    have hr : r j < m := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
    have hm := Nat.mul_le_mul_right n hr
    rw [Nat.succ_mul] at hm
    apply List.ext_getElem (by simp [hu];omega)
    intro i hi _
    have hi' : i<n := by simpa using hi
    have li : r j*n+i < u.length := by omega
    simp only [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
    rw [← bits_testBit]
    apply bits_eq
    intro l hl
    have ht := word_index hi' hl
    simp only [y,rotBlocks,wires_run,Function.comp_apply,Nat.zero_add,Nat.add_mul (j*n) i k,
      Nat.mul_assoc j n k,Nat.add_assoc,div_word _ ht,mod_word _ ht,Pin.read]
    change x (r j*(n*k)+(i*k+l)) = _
    rw [← Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul]
    simp [x,portIn_at u (stream cs) (word_index hr hi') hl,List.getD,li]

theorem head_bit {a : Nat} (ha : a < 2) : a.testBit 0 = decide (a ≠ 0) := by
  interval_cases a <;> rfl

theorem kernel_Mask : HasKernel Mask 2 := by
  intro ps hl
  match ps,hl with
  | [n,k],_ =>
    refine ⟨⟨mask (n*k),none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨v,u,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from (hx.2 _ List.mem_cons_self).1)
    have ha : a < 2 := (hx.2 _ List.mem_cons_self).2 _ List.mem_cons_self
    have hu : u.length = n := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    let x := portIn 1 1 [a] (portIn n k u (stream cs))
    change some [portOut n k ((mask (n*k)).run x)] =
      some [if a = 0 then zeros n else (fit n u).map (· % 2^k)]
    have e : x 0 = decide (a ≠ 0) := by
      simpa [x,List.getD,head_bit ha] using
        portIn_at [a] (portIn n k u (stream cs)) (by decide : 0<1) (by decide : 0<1)
    rw [fit_of_length hu]
    congr 2
    split
    · rename_i h
      apply portOut_eq (by simp [zeros]) (by simp [zeros])
      intro j hj i hi
      rw [Nat.zero_add,mask_bit _ _ (word_index hj hi),e]
      simp [h,zeros,List.getD,hj]
    · rename_i h
      apply List.ext_getElem (by simp [portOut,hu])
      intro j hj hj'
      have he : j < n := by simpa [portOut] using hj
      simp only [portOut,List.getElem_map,List.getElem_range]
      rw [← bits_testBit]
      apply bits_eq
      intro i hi
      rw [Nat.zero_add,mask_bit _ _ (word_index he hi),e,decide_eq_true h,Bool.true_and]
      change portIn 1 1 [a] _ (1+(j*k+i)) = _
      rw [portIn,Nat.one_mul,append_right,portIn_at _ _ he hi]
      simp [List.getD,show j < u.length by omega]

private theorem gated (x : Bus) (j : Nat) (c : Prop) [Decidable c] :
    Pin.read x (if c then .input j else .lit false) = (decide c && x j) := by
  by_cases h : c <;> simp [h,Pin.read]

theorem kernel_EncBit : HasKernel EncBit 2 := by
  intro ps hl
  match ps,hl with
  | [n,k],_ =>
    refine ⟨⟨encBit k,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from (hx.2 _ List.mem_cons_self).1)
    have ha : a < 2 := (hx.2 _ List.mem_cons_self).2 _ List.mem_cons_self
    let x := portIn 1 1 [a] (stream cs)
    change some [portOut n k ((encBit k).run x)] =
      some [rcoefs n k (if a = 0 then 0 else algebraMap (Z k) (RR n k) (2^(k-1)))]
    congr 2
    apply write_ring
    intro j hj i hi
    have e : x 0 = decide (a ≠ 0) := by
      simpa [x,List.getD,head_bit ha] using portIn_at [a] (stream cs)
        (by decide : 0<1) (by decide : 0<1)
    have h : j*k+i = k-1 ↔ j=0 ∧ i=k-1 := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_mul];omega
    have hk : k-1 < k := by omega
    simp only [Nat.zero_add,encBit,wires_run,Function.comp_apply,h,coefG_of_lt _ hj]
    rw [gated,e]
    by_cases h0 : a = 0
    · simp [h0]
    rw [ite_eq_right h0,Negacyclic.coeffs_algebraMap]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0,pow_bit _ hi,Nat.mod_eq_of_lt hk]
      simp [hj0,h0]
    · simp [hj0]

theorem kernel_SampleBit : HasKernel SampleBit 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨sampleBit n k,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleBit n k).run (stream cs))] =
      some [rlist n k m fun r => bitVal (SigabaNeo.CoinBlocks.bit cs r)]
    congr 2
    apply write_blocks
    intro r hr j hj i hi
    have ht := word_index hj hi
    have he : j*k+i = 0 ↔ j=0 ∧ i=0 := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_mul];omega
    rw [Nat.add_assoc,sampleBit,wires_run,Function.comp_apply,div_word _ ht,mod_word _ ht,
      coefG_of_lt _ hj]
    have ev : (bitVal (SigabaNeo.CoinBlocks.bit cs r) : RR n k) =
        algebraMap (Z k) (RR n k) (if stream cs r then 2^0 else 0) := by
      change (if stream cs r then 1 else 0) = _
      split <;> simp
    rw [ev,Negacyclic.coeffs_algebraMap]
    simp only [he,gated]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      cases hs : stream cs r
      · simp [hj0]
      · rw [ite_eq_left rfl,pow_bit _ hi,Nat.zero_mod]
        simp [hj0]
    · simp [hj0]

end SigabaNeo.Circuit.Direct.Kernels
