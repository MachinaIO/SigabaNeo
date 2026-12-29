import PE.ExpLUT.Direct.FieldOutput

/-! Convert the start and end registers into a shift and a field length. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Frames
open FieldSpec


variable {j count n v w l : Nat} {x : Bus} {s : State} {bs : List Bool}

private theorem length_bits (h : Registers w x s) (h1 : s.first < 2^w) (h2 : s.last < 2^w)
    (hc : s.first+2*s.p.f.length=s.last) (i : Nat) (hi : i<w) :
    (pair (w-1) (seq (binary w (sub w) (wire (2+2*w)) (wire (2+w))) (wire 1))
      (constant 0)).run x i = s.p.f.length.testBit i := by
  rw [pair_run]
  by_cases hlt : i<w-1
  · rw [append_left hlt,seq_run,wire_at,binary_run,full_sub h2 h1]
    · rw [show s.last+2^w-s.first=2^w+2*s.p.f.length by omega,
        Nat.testBit_two_pow_add_gt (by omega : 1+i<w),Nat.add_comm 1 i,← Nat.testBit_div_two]
      simp
    · intro l hl
      rw [Nat.zero_add,append_left hl,wire_at,h.last l hl]
    · intro l hl
      rw [append_right,wire_at,h.first l hl]
  · have hh : s.p.f.length < 2^i := by
      rw [show w=i+1 by omega,pow_succ] at h2
      omega
    simp [append,hlt,constant_run,Nat.testBit_lt_two_pow hh]

theorem parse_correct (m exact : Nat) (hv : v ≤ w) (hn : n < 2^w) (hj : j < count)
    (h : Registers w x (state j bs)) (len : bs.length ≤ n)
    (hd : ∀ i < bs.length, x (2+3*w+i) = stream bs i) :
    Written m v ((fieldParse n v w count m exact).run x) (field? count j m exact bs) := by
  let s := state j bs
  let ok := !s.p.d && !s.p.o && decide (s.p.t=count)
  let valid := band (inv (bor (wire 0) (wire 1))) (seq (wire 2) (isValue w count))
  let size := seq (binary w (sub w) (wire (2+2*w)) (wire (2+w))) (wire 1)
  let off := seq (pair n (wire (2+3*w)) (wire (2+w))) (shiftRight n w)
  let y := append 1 (valid.run x) (append w ((pair (w-1) size (constant 0)).run x) (off.run x))
  have good : Good j bs s := state_good j bs
  have ht : s.p.t < 2^w := lt_of_le_of_lt (good.count.trans len) hn
  have h1 : s.first < 2^w := lt_of_le_of_lt (good.first.trans len) hn
  have h2 : s.last < 2^w := lt_of_le_of_lt (good.last.trans len) hn
  have hy : y 0 = ok := by
    rw [show y 0 = valid.run x 0 from append_left (by decide : 0<1)]
    unfold valid
    rw [band_bit,inv_bit,bor_bit,wire_id,wire_at,Nat.add_zero,h.data,h.opened,seq_run,
      isValue_bit _ ht (by intro i hi;rw [wire_at,h.count i hi])]
    simp [ok,s,eq_comm]
  have result : field? count j m exact bs = if ok && lenOk m exact s.p.f then some s.p.f else none := by
    simp only [field_state,hj,decide_true,Bool.and_true,ok,s]
  rw [result,fieldParse,seq_run,pair_run,pair_run]
  apply output (x:=y) m v exact hv hy
  intro ho
  have he : s.p.t = count := of_decide_eq_true (Bool.and_eq_true_iff.mp ho).2
  have hc := good.complete (by omega : j<s.p.t)
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    change append 1 _ _ (1+i) = _
    rw [append_right,append_left hi]
    exact length_bits h h1 h2 hc i hi
  · intro i hi
    obtain ⟨hp,hr⟩ := good.data i hi
    refine ⟨by omega,?_⟩
    have hit : 2*i+1+s.first < n := by omega
    rw [show 1+w+2*i+1 = 1+(w+(2*i+1)) by omega]
    unfold y off
    rw [append_right,append_right,seq_run,pair_run,shift_bit _ h1 _ _ (by omega : 2*i+1<n),
      ite_eq_left hit,append_left hit,wire_at,show 2*i+1+s.first = s.first+2*i+1 by omega,
      hd _ hp,hr]
    intro l hl
    rw [append_right,wire_at,h.first l hl]

theorem field_correct (count j m exact : Nat) (hl : l < 2^v)
    (len : bs.length=n) (h : ∀ t < n, x t = stream bs t) (hx : Holds x n v l) :
    Written m v ((field n v count j m exact).run x) (field? count j m exact (bs.take l)) := by
  have hlen : (bs.take l).length ≤ n := by simp [len]
  rw [field]
  split
  · rename_i hb
    have bad : field? count j m exact (bs.take l) = none := by
      rw [field_state]
      dsimp only
      split
      · rename_i hh
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
        have := (state_good j (bs.take l)).count
        omega
      · rfl
    rw [bad]
    exact zero _ _ _
  · rename_i hb
    let w := max v (n.log2+1)
    have hv : v ≤ w := le_max_left _ _
    have hn : n < 2^w := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hg := scan_correct j hn hv hl len h hx
    rw [bind_run]
    apply parse_correct m exact hv hn (by omega : j<count) (carry hg x) hlen
    intro i hi
    rw [append_right,h _ (by omega),stream_take,ite_eq_left (by rw [List.length_take] at hi;omega)]

end Frames

end AdvancedCryptography.ExpLUT.Arch.NAND
