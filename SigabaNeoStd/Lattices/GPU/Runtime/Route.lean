import SigabaNeoStd.Lattices.GPU.Runtime.Coins
import SigabaNeoStd.Circuit.RingOps.Direct.Scale

/-! Element selection, canonical digits, signed permutations, and gadget
scaling on the ring ports. Public permutations are indexing operations.
The two products in each gadget row are shared across all K columns. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Cslib SigabaNeo.Circuit.RingOps SigabaNeo.Lattices SigabaNeo.Lattices.Algo NegaG
open SigabaNeo.Circuit.Ops

namespace Route

variable {N K n : ℕ} {l : List Artifact} (h : HasImages l)

/-- Select between arrays of ring coefficients, retaining their canonical
representatives. -/
def pick (n : ℕ) (b : ℕ → Bool) (x y : ℕ → ZMod (modQ K)) :
    Checked l (ℕ → ZMod (modQ K)) :=
  (Digits.select h n K b (fun i => (x i).val) (fun i => (y i).val)).map fun z i =>
    (z i : ZMod (modQ K))

theorem value_pick (hK : 0 < K) (b : ℕ → Bool) (x y : ℕ → ZMod (modQ K))
    {i : ℕ} (hi : i < n) :
    (pick h n b x y).value i = if b i then x i else y i := by
  let := neZero_modQ hK
  rw [pick,Checked.value_map,Digits.value_select _ _ _ _ _ hi (by split <;> exact Ring.val_lt hK _)]
  split <;> exact ZMod.natCast_zmod_val _

theorem same (n : ℕ) (x y : ℕ → RR N K) (e : 0 < K → ∀ r < n, x r = y r) :
    rlist N K n x = rlist N K n y := by
  cases K with
  | zero => simp [rlist,rcoefs,Nat.mod_one]
  | succ k => exact rlist_congr (e (Nat.succ_pos _))

def mask (n w c : ℕ) (xs : List ℕ) : Checked l (List ℕ) :=
  let a := (Arrays.indexed (fit n xs) 0).get
  (Digits.select h n w (fun _ => decide (c = 0)) (fun _ => 0)
    (fun i => a i % 2^w)).map fun z => (List.range n).map z

theorem value_mask (n w c : ℕ) (xs : List ℕ) :
    (mask h n w c xs).value =
      if c = 0 then zeros n else (fit n xs).map (· % 2^w) := by
  have len : (fit n xs).length = n := by simp [fit]
  rw [mask,Arrays.indexed_eq,Checked.value_map]
  apply List.ext_getElem
  · split <;> simp [zeros,len]
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range,Digits.value_select _ _ _ _ _ hi (by
    split
    · exact Nat.two_pow_pos _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases a : c = 0
  · simp [a,zeros]
  · simp [a,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i < (fit n xs).length by omega)]

def encodeBit (N K c : ℕ) : Checked l (List ℕ) :=
  (pick h N (K := K) (fun i => decide (c ≠ 0 ∧ i = 0)) (fun _ => 2^(K-1))
    (fun _ => 0)).map fun z => rcoefs N K (Negacyclic.ofCoeffs (fun i => z i))

theorem value_encodeBit (N K c : ℕ) :
    (encodeBit h N K c).value = rcoefs N K (if c = 0 then 0 else
      algebraMap (ZMod (modQ K)) (RR N K) (2^(K-1))) := by
  rw [encodeBit,Checked.value_map,rcoefs,rcoefs]
  apply congrArg List.ofFn
  funext i
  cases K with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Negacyclic.coeffs_ofCoeffs,value_pick _ (Nat.succ_pos k) _ _ _ i.isLt]
    by_cases hc : c = 0
    · simp [hc]
    · rw [ite_eq_right hc,Negacyclic.coeffs_algebraMap];simp [hc]

/-- Input ports carry K-bit words. Larger values in a raw component call
are reduced first so that this function is total on malformed arguments. -/
def input (N K : ℕ) (xs : List ℕ) (r i : ℕ) : ℕ :=
  let v := (xs.drop (r*N)).getD i 0
  if v < 2^K then v else v % modQ K

theorem input_lt (N K : ℕ) (hK : 0 < K) (xs : List ℕ) (r i : ℕ) :
    input N K xs r i < 2^K := by
  let := neZero_modQ hK
  simp only [input]
  split
  · assumption
  · exact (Nat.mod_lt _ (NeZero.pos (modQ K))).trans_le (Nat.sub_le _ _)

theorem input_eq (N K : ℕ) (xs : List ℕ) (r : ℕ) (i : Fin N) :
    (input N K xs r i : ZMod (modQ K)) = (relems N K xs r).coeffs i := by
  simp only [input,relems,relem,Negacyclic.coeffs_ofCoeffs]
  split
  · rfl
  · rw [ZMod.natCast_mod]

def source (N K : ℕ) (xs : List ℕ) (src : ℕ → ℕ) : Arrays.View ℕ :=
  let read := (Arrays.indexed xs 0).get
  ⟨fun i =>
    let v := read (src (i/N)*N+i%N)
    if v < 2^K then v else v % modQ K⟩

theorem source_eq (N K : ℕ) (xs : List ℕ) (src : ℕ → ℕ) (i : ℕ) :
    (source N K xs src).get i = input N K xs (src (i/N)) (i%N) := by
  simp only [source,Arrays.indexed_eq,input,List.getD_eq_getElem?_getD,List.getElem?_drop]

def digits (n N K : ℕ) (xs : List ℕ) (src : ℕ → ℕ) : Checked l (List ℕ) :=
  (Coins.reduce h (n*N) K K (source N K xs src).get).map fun z =>
    rlist N K (n*K) (fun q => Negacyclic.ofCoeffs fun i =>
      if (z (q/K*N+i) : ZMod (modQ K)).val.testBit (q%K) then 1 else 0)

theorem value_digits (n N K : ℕ) (xs : List ℕ) (src : ℕ → ℕ) :
    (digits h n N K xs src).value =
      rlist N K (n*K) (fun q => binaryDigit (relems N K xs (src (q/K))) (q%K)) := by
  rw [digits,Checked.value_map]
  apply same
  intro hK q hq
  have ht := (Nat.div_lt_iff_lt_mul hK).mpr hq
  apply Negacyclic.ext
  funext i
  have hi := Digits.within ht i.isLt
  rw [Negacyclic.coeffs_ofCoeffs,Coins.value_reduce h K K (source N K xs src).get hi
    (by rw [source_eq]; exact input_lt _ _ hK _ _ _),source_eq,Digits.row _ i.isLt,Digits.column _ i.isLt,input_eq]
  rfl

def inverse (n N K : ℕ) (xs : List ℕ) :=
  digits h (n*2) N K xs (fun r => r%2*n + r/2)

theorem value_inverse (n N K : ℕ) (xs : List ℕ) :
    (inverse h n N K xs).value =
      rlist N K (n*(2*K)) (fun q =>
        binaryDigit (relems N K xs (q%(2*K)/K*n+q/(2*K))) (q%K)) := by
  rw [inverse,value_digits,Nat.mul_assoc]
  apply rlist_congr
  intro r _
  rw [Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,Nat.mul_comm K 2]

def scale (a : RR N K) (s : ℕ) : RR N K :=
  Negacyclic.ofCoeffs fun i => ((a.coeffs i).val <<< s : ℕ)

theorem scale_eq (hK : 0 < K) (a : RR N K) (s : ℕ) : scale a s = a * gad N K s := by
  let := neZero_modQ hK
  apply Negacyclic.ext
  funext i
  have eq := SigabaNeo.Circuit.Direct.Kernels.scale_bit a s i.isLt
  rw [coefG_val,coefG_val] at eq
  rw [scale,Negacyclic.coeffs_ofCoeffs,eq,Nat.shiftLeft_eq,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]

def scaled (m : ℕ) (x y : ℕ → RR N K) : Checked l (List ℕ) :=
  (Ring.entries h (m*2) 1 (fun r _ => x (r/2)) (fun r _ => y (r%2))).map fun z =>
    rlist N K (m*(2*K)) (fun q => scale (z (q/K)) (q%K))

theorem value_scaled (m : ℕ) (x y : ℕ → RR N K) :
    (scaled h m x y).value =
      rlist N K (m*(2*K)) (fun q => x (q/(2*K)) * y (q%(2*K)/K) * gad N K (q%K)) := by
  rw [scaled,Checked.value_map]
  apply same
  intro hK q hq
  rw [← Nat.mul_assoc] at hq
  have ht := (Nat.div_lt_iff_lt_mul hK).mpr hq
  rw [scale_eq hK,Ring.value_entries _ hK _ _ _ _ ht,Finset.sum_range_one,
    Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,Nat.mul_comm K 2]

def decode (K v : ℕ) : Checked l Bool :=
  let a := 4 * (v : ZMod (modQ K)).valMinAbs.natAbs
  let b := modQ K
  (Order.lt h 1 ((max a b).log2+1) (fun _ => a) (fun _ => b)).map fun out => !(out 0)

theorem value_decode (K v : ℕ) :
    (decode h K v).value = decodeZMod (modQ K) (v : ZMod (modQ K)) := by
  let a := 4 * (v : ZMod (modQ K)).valMinAbs.natAbs
  let b := modQ K
  have big : max a b < 2^((max a b).log2+1) := Nat.lt_log2_self
  have lt := Order.value_lt h _ (fun _ => a) (fun _ => b) (by decide : 0 < 1)
    (lt_of_le_of_lt (le_max_left _ _) big) (lt_of_le_of_lt (le_max_right _ _) big)
  simp only [decode,Checked.value_map]
  change (!((Order.lt h 1 ((max a b).log2+1) (fun _ => a) (fun _ => b)).value 0)) = _
  rw [lt,decodeZMod]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]
  rw [← Int.ofNat_le]
  simp only [a,b,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]

end Route
end SigabaNeo.Lattices.GPU.Runtime
