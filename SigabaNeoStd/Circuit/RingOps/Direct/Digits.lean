import SigabaNeoStd.Circuit.RingOps.Direct.Ports
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Gadget decomposition and its transposed layout. The all-ones word
is normalized before projecting any of its bits. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m n k i j t : Nat} {x : Bus}

private theorem digit_bit (a : Z k) (b : Nat) (hi : i < k) :
    (if a.val.testBit b then (1 : Z k) else 0).val.testBit i =
      if i = 0 then a.val.testBit b else false := by
  by_cases hk : 1 < k
  · cases he : a.val.testBit b
    · simp
    · simp [Mersenne.val_one hk]
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := i))
  · have := nz (Nat.zero_lt_of_lt hi)
    have h := ZMod.val_lt a
    have q : Q k = 1 := by rw [show k = 1 by omega];rfl
    simp [show a.val = 0 by omega]

private def source (m k t : Nat) (tr : Bool) :=
  if tr then t/k%2*m + t/k/2 else t/k

private theorem digits_at (tr : Bool) (xs : List Nat) (tail : Bus) (hx : ∀ a ∈ xs, a < 2^k)
    (hi : i < n) (ht : 0 < k → source m k t tr < (if tr then 2*m else m)) :
    let d := (if tr then 2*m else m)*n
    let y := (Block.digits m n k tr).run (portIn d k xs tail)
    At y ((t*n+i)*k) (coefG (binaryDigit (relems n k xs (source m k t tr)) (t%k)) i) := by
  dsimp only
  intro l hl
  rw [coefG_of_lt _ hi,coeffs_binaryDigit,ArithAddTM.coeffs_relems,digit_bit _ _ hl]
  have hk := Nat.zero_lt_of_lt hl
  have hc := canonical_at (raw_in hx tail (word_index (ht hk) hi)) (word_index (ht hk) hi)
  simp only [Block.digits,seq_run,wires_run,Function.comp_apply,div_word _ hl,mod_word _ hl,
    div_word _ hi,mod_word _ hi]
  change Pin.read _ (if l = 0 then .input ((source m k t tr*n+i)*k+t%k) else .lit false) = _
  by_cases e : l = 0
  · rw [ite_eq_left e,ite_eq_left e]
    exact hc (t%k) (Nat.mod_lt _ hk)
  · rw [ite_eq_right e,ite_eq_right e];rfl

theorem kernel_GDec : HasKernel GDec 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨Block.digits m n k false,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    change some [portOut (m*k*n) k ((Block.digits m n k false).run (portIn (m*n) k u (stream cs)))] =
      some [rlist n k (m*k) fun t => binaryDigit (relems n k u (t/k)) (t%k)]
    congr 2
    apply write_rings
    intro t ht i hi
    exact digits_at (m := m) (t := t) false u (stream cs) hu hi
      (fun hk => (Nat.div_lt_iff_lt_mul hk).mpr ht)

theorem kernel_GInvT : HasKernel GInvT 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨Block.digits m n k true,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    change some [portOut (m*(2*k)*n) k ((Block.digits m n k true).run (portIn (2*m*n) k u (stream cs)))] =
      some [rlist n k (m*(2*k)) fun t =>
        binaryDigit (relems n k u (t%(2*k)/k*m + t/(2*k))) (t%k)]
    congr 2
    apply write_rings
    intro t ht i hi
    have bound : 0 < k → source m k t true < (if true then 2*m else m) := by
      intro hk
      have e : t/(2*k) < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht
      rw [Nat.mul_comm 2 k,← Nat.div_div_eq_div_mul] at e
      exact word_index (Nat.mod_lt _ (by decide : 0<2)) e
    rw [Nat.mod_mul_left_div_self,Nat.mul_comm 2 k,← Nat.div_div_eq_div_mul]
    exact digits_at true u (stream cs) hu hi bound

end SigabaNeo.Circuit.Direct.Kernels
