import PE.ExpLUT.Direct.FieldScan

/-! Length and validity checks, data extraction and zeroing of malformed frames. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Frames
open FieldSpec


variable {m n w v exact : Nat} {x : Bus} {f : List Bool} {ok : Bool}

structure Written (m v : Nat) (x : Bus) (result : Option (List Bool)) : Prop where
  data : ∀ i < m, x i = stream (result.getD []) i
  size : Holds x m v (result.getD []).length
  accept : x (m+v) = result.isSome

theorem zero (m v : Nat) (x : Bus) : Written m v ((constant 0).run x) none := by
  constructor <;> simp [constant_run,stream,List.getD,Holds]

private theorem size_bit (m exact : Nat) (h : Holds x 1 w f.length) (hf : f.length < 2^w) :
    (seq (wire 1) (if exact = 1 then isValue w m else
      if m ≥ 2^w-1 then constant 1 else inv (before w m))).run x 0 = lenOk m exact f := by
  have he (i : Nat) (hi : i<w) : (wire 1).run x i = f.length.testBit i := h i hi
  rw [seq_run,lenOk]
  split
  · rw [isValue_bit _ hf he]
    simp [eq_comm]
  split
  · rw [constant_run,decide_eq_true (by omega : f.length ≤ m)]
    rfl
  rw [inv_bit,before_bit _ hf he]
  by_cases h : m < f.length
  · rw [decide_eq_true h,decide_eq_false (by omega : ¬f.length ≤ m)];rfl
  · rw [decide_eq_false h,decide_eq_true (by omega : f.length ≤ m)];rfl

private theorem extract (m : Nat) (h : Holds x 1 w f.length) (hf : f.length < 2^w)
    (hd : ∀ i < f.length, 2*i+1 < n ∧ x (1+w+2*i+1) = stream f i) :
    ∀ i < m, (via (append m (fun i =>
      if 2*i+1 < n then .input (1+w+2*i+1) else .lit false) (pins 1))
      (padded m w)).run x i = stream f i := by
  intro i hi
  rw [via_run,padded_bit _ hf _ i hi]
  · split
    · rename_i hh
      have hr := hd i hh
      simp only [Function.comp_apply,append_left hi,hr.1,ite_true,Pin.read,hr.2]
    · exact (stream_after (by omega)).symm
  intro j hj
  simp only [Function.comp_apply,append_right,pins,Pin.read,h _ hj]

theorem output (m v exact : Nat) (hv : v ≤ w) (hx : x 0 = ok)
    (he : ok → f.length < 2^w ∧ Holds x 1 w f.length ∧
      ∀ i < f.length, 2*i+1 < n ∧ x (1+w+2*i+1) = stream f i) :
    Written m v ((fieldOutput n v w m exact).run x)
      (if ok && lenOk m exact f then some f else none) := by
  let sizeOK := if exact = 1 then isValue w m else
    if m ≥ 2^w-1 then constant 1 else inv (before w m)
  let check := band (wire 0) (seq (wire 1) sizeOK)
  let data := via (append m (fun i =>
    if 2*i+1 < n then .input (1+w+2*i+1) else .lit false) (pins 1)) (padded m w)
  let contents := pair m data (pair v (wire 1) (constant 1))
  have hc : check.run x 0 = (ok && lenOk m exact f) := by
    rw [show check = band (wire 0) (seq (wire 1) sizeOK) from rfl,band_bit,wire_id,hx]
    by_cases hy : ok
    · rw [size_bit m exact (he hy).2.1 (he hy).1]
    · simp [hy]
  have bit (i : Nat) (hi : i<m+v+1) :
      (fieldOutput n v w m exact).run x i = ((ok && lenOk m exact f) && contents.run x i) := by
    change (seq (pair 1 check contents) (mask (m+v+1))).run x i = _
    rw [seq_run,mask_bit _ _ hi,pair_run,append_left (by decide : 0<1),append_right,hc]
  split
  · rename_i good
    obtain ⟨hf,hs,hd⟩ := he (Bool.and_eq_true_iff.mp good).1
    constructor
    · intro i hi
      rw [bit _ (by omega),good,Bool.true_and,pair_run,append_left hi]
      exact extract m hs hf hd i hi
    · intro i hi
      rw [bit _ (by omega),good,Bool.true_and,pair_run,append_right,pair_run,append_left hi,
        wire_at,hs i (by omega)]
      rfl
    · rw [bit _ (by omega),good,Bool.true_and,pair_run,append_right,pair_run]
      change append v _ _ (v+0) = _
      rw [append_right,constant_run]
      rfl
  · rename_i bad
    constructor
    · intro i hi
      rw [bit _ (by omega)]
      simp [bad,stream,List.getD]
    · intro i hi
      rw [bit _ (by omega)]
      simp [bad]
    · rw [bit _ (by omega)]
      simp [bad]

end Frames

end AdvancedCryptography.ExpLUT.Arch.NAND
