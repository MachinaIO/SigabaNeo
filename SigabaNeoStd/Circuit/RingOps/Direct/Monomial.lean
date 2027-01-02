import SigabaNeoStd.Circuit.RingOps.Direct.Ports
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Multiplication by a public monomial is a signed cyclic shift. A secret
exponent selects one such shift per bit, sharing the previous result. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k i e : Nat} {a : RR n k} {x : Bus}

private theorem sign_at (e : Nat) (hi : i < n) :
    let j := e%n
    let u := (i+n-j)%n
    ((u+e)%(2*n) ≥ n) ↔ ((j ≤ i ∧ e%(2*n) ≥ n) ∨ (i < j ∧ e%(2*n) < n)) := by
  dsimp only
  rw [← Nat.add_mod_mod _ e (2*n)]
  have hn := Nat.zero_lt_of_lt hi
  have hv := Nat.mod_lt e (by omega : 0<2*n)
  have hm := Nat.mod_lt e hn
  have eq := Nat.mod_mul_left_mod e 2 n
  generalize e%(2*n) = v at hv eq ⊢
  generalize e%n = j at hm eq ⊢
  have h : (i+n-j)%n = if j ≤ i then i-j else i+n-j := by
    split
    · rw [show i+n-j = n+(i-j) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  by_cases he : v < n
  · rw [Nat.mod_eq_of_lt he] at eq
    split <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : v ≥ n),Nat.mod_eq_of_lt (by omega)] at eq
    split
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    · rw [Nat.mod_eq_sub_mod (by omega : i+n-j+v ≥ 2*n),Nat.mod_eq_of_lt (by omega)];omega

theorem shift_coeff (a : RR n k) (e : Nat) (hi : i < n) :
    let u := (i+n-e%n)%n
    coefG (a * monoX n ^ e) i = if (u+e)%(2*n) ≥ n then -coefG a u else coefG a u := by
  dsimp only
  have hn := Nat.zero_lt_of_lt hi
  have hj := Nat.mod_lt e hn
  rw [coefG_of_lt _ hi,coeffs_mul_eq_sumG,Finset.sum_eq_single_of_mem (e%n)
    (Finset.mem_range.mpr hj) (by
      intro j h ne
      have hj' := Finset.mem_range.mp h
      have hz : coefG (monoX n ^ e : RR n k) j = 0 := by
        rw [coefG_of_lt _ hj',coeffs_monoX_pow,ite_eq_right ne]
      simp [negaTerm,hz])]
  have ht : coefG (monoX n ^ e : RR n k) (e%n) =
      if e%(2*n) ≥ n then -1 else 1 := by
    rw [coefG_of_lt _ hj,coeffs_monoX_pow,ite_eq_left rfl,Nat.mul_comm 2 n,Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (e/n) with h0|h1
    · simp [h0,Nat.not_le.mpr hj]
    · simp [h1]
  have hs := sign_at e hi
  dsimp only at hs
  simp only [negaTerm,ht,hs]
  by_cases h : e%n ≤ i
  · rw [show (i+n-e%n)%n = i-e%n by
      rw [show i+n-e%n=n+(i-e%n) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]]
    simp [h,Nat.not_lt.mpr h]
  · rw [Nat.mod_eq_of_lt (by omega : i+n-e%n < n),Nat.add_comm n i]
    simp [h,Nat.lt_of_not_ge h]
    split_ifs <;> first | omega | simp

theorem rotate_at (e : Nat) (h : RingAt x 0 a) :
    RingAt ((Block.rotate n k e).run x) 0 (a * monoX n ^ e) := by
  intro i hi
  let u := (i+n-e%n)%n
  let y := Pin.read x ∘ append 1 (fun _ => .lit ((u+e)%(2*n) ≥ n)) (pins (u*k))
  have ha : At y 1 (coefG a u) := (h u (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).map (by
    intro j hj
    simp only [y,Function.comp_apply,append_right,pins,Pin.read,Nat.zero_add])
  have es := signed_at ha
  have he : y 0 = decide ((u+e)%(2*n) ≥ n) := rfl
  simp only [he,decide_eq_true_eq] at es
  intro j hj
  rw [Nat.zero_add,Block.rotate,batch_at _ _ _ i hi _ hj,shift_coeff a e hi]
  exact es.bit j hj

theorem mux_ring {x y z : Bus} {a b : RR n k} (ha : RingAt y 0 a) (hb : RingAt z 0 b) :
    RingAt ((mux (n*k)).run (append 1 x (append (n*k) y z))) 0 (if x 0 then a else b) := by
  intro i hi j hj
  have h := word_index hi hj
  rw [Nat.zero_add,mux_bit _ _ h,append_left (by decide : 0<1),append_right,
    Nat.add_assoc,append_right,append_left h,append_right]
  cases x 0
  · exact hb.bit i hi j hj
  · exact ha.bit i hi j hj

theorem ring_one (x : Bus) :
    RingAt ((constant (if k > 1 then 1 else 0)).run x) 0 (1 : RR n k) := by
  intro i hi j hj
  have he : i*k+j = 0 ↔ i=0 ∧ j=0 := by
    cases i with
    | zero => simp
    | succ i => rw [Nat.succ_mul];omega
  have hone : (1 : RR n k) = algebraMap (Z k) (RR n k) (2^0) := by simp
  have bit1 (l : Nat) : Nat.testBit 1 l = decide (l=0) := by
    simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := l))
  rw [Nat.zero_add,constant_run,hone,coefG_of_lt _ hi,Negacyclic.coeffs_algebraMap]
  by_cases hi0 : i = 0
  · rw [ite_eq_left hi0,pow_bit _ hj,Nat.zero_mod]
    split
    · rename_i h
      rw [bit1]
      simp [h,hi0]
    · rename_i h
      simp [h]
  · rw [ite_eq_right hi0,ZMod.val_zero,Nat.zero_testBit]
    split
    · rw [bit1];simp only [he,hi0,false_and,decide_false]
    · exact Nat.zero_testBit _

private theorem exponent_step (m u b : Nat) :
    (monoX n : RR n k)^(m*(u%2^(b+1))) =
      if u.testBit b then monoX n ^ (m*(u%2^b)) * monoX n ^ (m*2^b)
      else monoX n ^ (m*(u%2^b)) := by
  rw [Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (u/2^b) with h|h <;> simp [h,Nat.mul_add,pow_add]

theorem monomial_at (m u b : Nat) (h : Holds x 0 b u) :
    RingAt ((monomial n k m b).run x) 0 ((monoX n : RR n k)^(m*(u%2^b))) := by
  induction b with
  | zero =>
    rw [Block.monomial,pow_zero,Nat.mod_one,Nat.mul_zero,pow_zero]
    exact ring_one _
  | succ b ih =>
    let a := (monoX n : RR n k)^(m*(u%2^b))
    let y := (monomial n k m b).run x
    have a0 : RingAt y 0 a := ih (fun _ hi => h _ (by omega))
    have a1 : RingAt (append (n*k) y x) 0 a :=
      a0.map (by intro i hi;rw [Nat.zero_add,append_left hi])
    have ha := rotate_at (m*2^b) a1
    have out := mux_ring (x := (wire (n*k+b)).run (append (n*k) y x)) ha a1
    have e : x b = u.testBit b := by simpa using h b (Nat.lt_succ_self _)
    rw [wire_at,Nat.add_zero,append_right,e] at out
    rw [Block.monomial,bind_run,seq_run,pair_run,pair_run,wire_id,exponent_step]
    exact out

theorem kernel_MonoMul : HasKernel MonoMul 4 := by
  intro ps hl
  match ps,hl with
  | [n,k,e,m],_ =>
    refine ⟨⟨monomial n k m e,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from (hx.2 _ List.mem_cons_self).1)
    have ha : a < 2^e := (hx.2 _ List.mem_cons_self).2 _ List.mem_cons_self
    let x := portIn 1 e [a] (stream cs)
    have hu : Holds x 0 e a := by
      intro i hi
      simpa [x,List.getD] using portIn_at [a] (stream cs) (by decide : 0<1) hi
    change some [portOut n k ((monomial n k m e).run x)] = some [rcoefs n k (monoX n ^ (m*a))]
    rw [write_ring (monomial_at (n := n) (k := k) m a e hu),Nat.mod_eq_of_lt ha]
    rfl

end SigabaNeo.Circuit.Direct.Kernels
