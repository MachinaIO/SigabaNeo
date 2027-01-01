import SigabaNeoStd.Circuit.Direct.Population
import SigabaNeoStd.Circuit.RingOps.Direct.Monomial
import SigabaNeoStd.Circuit.RingOps.Direct.Products
import SigabaNeoStd.Circuit.RingOps.Direct.Routing

/-! Table inputs. Both modes share the word extraction and each selected
polynomial is reused for every output column. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k e n b u j t : Nat} {x : Bus}

private theorem scalar (hu : u < 2^e) (h : Holds x 0 e u) :
    RingAt ((lutScalar k e).run x) 0 (u : RR n k) := by
  have hr := reduce_at (k := k) hu h
  intro i hi l hl
  rw [Nat.zero_add,coefG_of_lt _ hi,Negacyclic.coeffs_natCast,lutScalar,
    seq_run,seq_run,pair_run,wire_id,wires_run,Function.comp_apply]
  by_cases h0 : i = 0
  · rw [ite_eq_left h0,h0,Nat.zero_mul,Nat.zero_add,append_left hl]
    exact hr l hl
  · have he : ¬ i*k+l < k := by
      cases i with
      | zero => contradiction
      | succ i => rw [Nat.succ_mul];omega
    rw [ite_eq_right h0,ZMod.val_zero,Nat.zero_testBit,append,ite_eq_right he]
    simp [literal,Pin.read]

def tableValue (n k md u : Nat) : RR n k :=
  if md = 0 then monoX n ^ u else (u : RR n k)

theorem lut_input {xs : List Nat} (tail : Bus) (hx : ∀ a ∈ xs, a < 2^e)
    (hj : j < 2^b) (md : Nat) (hm : md < 2) :
    let x := portIn (2^b) e xs (portIn 1 1 [md] tail)
    RingAt ((lutBase n k b e).run x) (j*(n*k)) (tableValue n k md (xs.getD j 0)) := by
  let x := portIn (2^b) e xs (portIn 1 1 [md] tail)
  let y := Pin.read x ∘ append 1 (pins (2^b*e)) (pins (j*e))
  let u := xs.getD j 0
  have hy : y 0 = decide (md ≠ 0) := by
    simp only [y,Function.comp_apply,append_left (by decide : 0<1),pins,Pin.read,x,portIn,
      append_right]
    simpa [portIn,head_bit hm,List.getD] using!
      portIn_at [md] tail (by decide : 0<1) (by decide : 0<1)
  have hu : u < 2^e := by
    by_cases h : j < xs.length
    · simpa [u,List.getD,h] using hx _ (List.getElem_mem h)
    · simp [u,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  have h : Holds ((wire 1).run y) 0 e u := by
    intro i hi
    rw [Nat.zero_add,wire_at]
    simp only [y,Function.comp_apply,append_right,pins,Pin.read]
    exact portIn_at _ _ hj hi
  have mono := monomial_at (n := n) (k := k) 1 u e h
  rw [Nat.one_mul,Nat.mod_eq_of_lt hu] at mono
  have out := mux_ring (x := y) (scalar hu h) mono
  rw [hy] at out
  simp only [decide_eq_true_eq,ite_not] at out
  apply batch_ring hj
  rw [seq_run,pair_run,wire_id,seq_run,pair_run]
  exact out

end SigabaNeo.Circuit.Direct.Kernels
