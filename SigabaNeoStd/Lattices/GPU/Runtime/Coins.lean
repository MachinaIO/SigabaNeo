import SigabaNeoStd.Lattices.GPU.Runtime.Ring
import SigabaNeoStd.Lattices.GPU.Runtime.Order
import SigabaNeoStd.Machines.ComponentMachine.Basic

/-! All samplers use the bits of their own input tape. The binomial
coefficient is a difference of two population counts. It has a distinct
component and a distinct execution proof from the dyadic Gaussian. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open Cslib SigabaNeo.Circuit.RingOps SigabaNeo.Lattices SigabaNeo.CoinBlocks
namespace Coins

variable {l : List Artifact} (h : HasImages l) {n : ℕ}

/-- A random-access view with the same zero padding as the circuit.
Build the array once, independently of the number of blocks requested. -/
def blocks (k : ℕ) (cs : List Bool) : Arrays.View (List Bool) :=
  let get := (Arrays.indexed cs false).get
  ⟨fun j => List.ofFn fun i : Fin k => get (k*j+i)⟩

theorem blocks_eq (k : ℕ) (cs : List Bool) : (blocks k cs).get = block k cs := by
  rw [blocks,Arrays.indexed_eq]
  rfl

private def blockBit (k : ℕ) (cs : List Bool) : Arrays.View (ℕ → Bool) :=
  let get := (Arrays.indexed cs false).get
  ⟨fun j i => if i < k then get (k*j+i) else false⟩

private theorem blockBit_eq (k : ℕ) (cs : List Bool) :
    (blockBit k cs).get = fun j => bit (block k cs j) := by
  funext j i
  simp only [blockBit,Arrays.indexed_eq,block,bit,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

private def values (n k : ℕ) (cs : List Bool) : Arrays.View ℕ :=
  let chunks := (blocks k cs).get
  Arrays.memo n (fun i => Program.ofBitsBE (chunks i))

private theorem values_eq (n k : ℕ) (cs : List Bool) :
    (values n k cs).get = fun i => beVal k (block k cs i) := by
  rw [values,Arrays.memo_eq,blocks_eq]
  funext i
  rw [ComponentMachines.ofBitsBE_eq_bitsVal,← beVal_eq_bitsVal]
  simp [block]

def word (b : ℕ → Bool) : UInt64 :=
  UInt64.ofBitVec ((BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => b i)).setWidth 64)

theorem get (b : ℕ → Bool) {i : ℕ} (hi : i < 64) : (word b).toNat.testBit i = b i := by
  change ((BitVec.ofBoolListLE (List.ofFn fun j : Fin 64 => b j)).setWidth 64).getLsbD i = _
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE]
  rw [decide_eq_true hi,Bool.true_and,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),Option.getD_some,
    List.getElem_ofFn]

theorem ones (b : ℕ → Bool) :
    Wide.ones (word b) = ∑ j ∈ Finset.range 64, if b j then (1 : ℕ) else 0 := by
  unfold Wide.ones
  rw [← List.toFinset_card_of_nodup ((show (List.range 64).Nodup from List.nodup_range).filter _),
    List.toFinset_filter,List.toFinset_range,Finset.card_filter]
  exact Finset.sum_congr rfl fun i hi => by rw [get b (Finset.mem_range.mp hi)]

def packed (η : ℕ) (b : ℕ → ℕ → Bool) (r j : ℕ) :=
  word fun k => if j*64+k < η then b r (j*64+k) else false

def count (n η : ℕ) (b : ℕ → ℕ → Bool) : Checked l (ℕ → ℕ) :=
  let d := Digits.width η 64
  (Arrays.pop h (n*d) (fun k => packed η b (k/d) (k%d))).map
    fun z r => ∑ j ∈ Finset.range d, z (r*d+j)

theorem value_count (η : ℕ) (b : ℕ → ℕ → Bool) {r : ℕ} (hr : r < n) :
    (count h n η b).value r = (Finset.univ.filter fun i : Fin η => b r i).card := by
  let d := Digits.width η 64
  let f := fun k => if (if k < η then b r k else false) then (1 : ℕ) else 0
  have cover : η ≤ d*64 := by
    have := Nat.div_add_mod' (η-1) 64
    have := Nat.mod_lt (η-1) (by decide : 0 < 64)
    unfold d Digits.width
    rw [Nat.succ_mul]; omega
  rw [count,Checked.value_map,Finset.card_filter]
  refine Eq.trans (b := ∑ k ∈ Finset.range (d*64), f k) ?_ ?_
  · rw [Contraction.sum_rows]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Arrays.value_pop _ _ (Digits.within hr hj'),Digits.row _ hj',Digits.column _ hj',
      packed,ones]
  · have zero : ∀ k ∈ Finset.range (d*64), k ∉ Finset.range η → f k = 0 := by
      intro k _ hk; simp only [Finset.mem_range] at hk; simp [f,hk]
    rw [← Finset.sum_subset (Finset.range_mono cover) zero,
      Fin.sum_univ_eq_sum_range (fun i => if b r i then (1 : ℕ) else 0) η]
    exact Finset.sum_congr rfl fun i hi => by simp [f,Finset.mem_range.mp hi]

def cbd (n N K η : ℕ) (cs : List Bool) : Checked l (List ℕ) :=
  let tape := (blockBit (2*η) cs).get
  (count h (n*N) η tape).bind fun a =>
    (count h (n*N) η (fun r i => tape r (η+i))).map fun b =>
      (List.range (n*N)).map fun r =>
        (((a r : ℤ) - (b r : ℤ) : ZMod (modQ K))).val % 2^K

theorem value_cbd (n N K η : ℕ) (cs : List Bool) :
    (cbd h n N K η cs).value = sampleCoefs N K n (2*η) (cbdCoef K η) cs := by
  simp only [cbd,blockBit_eq,Checked.value_bind,Checked.value_map,sampleCoefs]
  apply List.map_congr_left
  intro r hr
  rw [value_count _ _ _ (List.mem_range.mp hr),value_count _ _ _ (List.mem_range.mp hr)]
  rfl

/-- One conditional subtraction handles both encodings of zero when the
source has at most K bits. Wider flood words retain the remaining quotient
until the final conversion to the ring port. -/
def reduce (n K bits : ℕ) (x : ℕ → ℕ) : Checked l (ℕ → ℕ) :=
  let w := max bits K
  (Order.lt h n w x (fun _ => modQ K)).bind fun keep =>
    Digits.select h n w keep x (fun i => x i - modQ K)

theorem value_reduce (K bits : ℕ) (x : ℕ → ℕ) {i : ℕ} (hi : i < n) (hx : x i < 2^bits) :
    ((reduce h n K bits x).value i : ZMod (modQ K)) = (x i : ZMod (modQ K)) := by
  have h₁ := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left bits K))
  have h₂ : modQ K < 2^max bits K := by
    have hk := Nat.two_pow_pos K
    exact lt_of_lt_of_le (by unfold modQ; omega : modQ K < 2^K)
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  simp only [reduce,Checked.value_bind]
  rw [Digits.value_select _ _ _ _ _ hi (by split <;> omega),Order.value_lt _ _ _ _ hi h₁ h₂]
  split
  · rfl
  · rename_i hn
    have ht : modQ K ≤ x i := Nat.le_of_not_gt (fun h => hn (decide_eq_true h))
    rw [Nat.cast_sub ht,ZMod.natCast_self,sub_zero]

def uniform (n N K B : ℕ) (cs : List Bool) : Checked l (List ℕ) :=
  (reduce h (n*N) K B (values (n*N) B cs).get).map fun z =>
    (List.range (n*N)).map fun i => (z i : ZMod (modQ K)).val % 2^K

theorem value_uniform (n N K B : ℕ) (cs : List Bool) :
    (uniform h n N K B cs).value =
      sampleCoefs N K n B (RingSampler.word (modQ K) B) cs := by
  rw [uniform,values_eq,Checked.value_map,sampleCoefs]
  apply List.map_congr_left
  intro i hi
  rw [value_reduce _ _ _ _ (List.mem_range.mp hi) (beVal_lt B _)]
  rfl

def bits (n N K : ℕ) (cs : List Bool) : Checked l (List ℕ) :=
  (Arrays.select h n (Arrays.indexed cs false).get (fun _ => 1) (fun _ => 0)).map fun z =>
    rlist N K n (fun r => bitVal (decide (z r = 1)))

theorem value_bits (n N K : ℕ) (cs : List Bool) :
    (bits h n N K cs).value = rlist N K n (fun r => bitVal (bit cs r)) := by
  rw [bits,Arrays.indexed_eq,Checked.value_map]
  apply rlist_congr
  intro r hr
  rw [Arrays.value_select _ _ _ _ hr]
  change bitVal (decide ((if bit cs r then 1 else (0 : UInt64)) = 1)) = _
  cases bit cs r <;> rfl

end Coins
end SigabaNeo.Lattices.GPU.Runtime
