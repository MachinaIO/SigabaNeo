import SigabaNeoStd.Circuit.Direct.Shift

/-! A decoder for a framed bit string followed by an arbitrary payload.
It stops counting at the first terminator, masks unused bits and shifts
the remaining input by the measured frame length. -/
namespace SigabaNeo.Circuit.Direct.Block
open Ops
set_option autoImplicit false

theorem wire_at (x : Bus) (i j : Nat) : (wire i).run x j = x (i+j) := rfl

def measureStep (w : Nat) :=
  bind 1 (band (wire 0) (wire (w+1))) <|
    pair 1 (wire 0) (binary w (add w) (wire 2) (pair 1 (wire 0) (constant 0)))

def measure (w t : Nat) :=
  fold t (w+1) (constant 1) (fun j => pins (2*j)) (measureStep w)

private theorem measure_next {w m : Nat} {a : Bool} (x : Bus) (ha : x 0 = a)
    (h : ∀ i < w, x (1+i) = m.testBit i) :
    let flag := a && x (w+1)
    let y := (measureStep w).run x
    y 0 = flag ∧ ∀ i < w, y (1+i) = (m+flag.toNat).testBit i := by
  let flag := a && x (w+1)
  let z := append 1 ((band (wire 0) (wire (w+1))).run x) x
  have hz : z 0 = flag := by
    change (band (wire 0) (wire (w+1))).run x 0 = _
    rw [band_bit,wire_id,wire_run,ha]
  dsimp only
  rw [measureStep,bind_run,pair_run]
  constructor
  · exact hz
  intro i hi
  rw [append_right,binary_run]
  apply add_low _ _ _ _ _ i hi
  · intro j hj
    rw [append_left hj,wire_at,show 2+j=1+(1+j) by omega,append_right,h _ hj]
  · intro j hj
    rw [append_right,pair_run,wire_id,constant_run]
    change append 1 z _ j = flag.toNat.testBit j
    cases j with
    | zero =>
      rw [append_left (by decide : 0 < 1),hz]
      cases flag <;> rfl
    | succ j =>
      rw [Nat.add_comm j 1,append_right]
      cases flag <;> simp [Nat.add_comm 1 j,Nat.testBit_succ]

theorem measure_bit {n : Nat} (w : Nat) (bs : List Bool) (x : Bus)
    (bound : 2*bs.length+1 ≤ n)
    (h : ∀ i < 2*bs.length+1, x i = stream (frameBits bs) i) :
    ∀ i < w, (measure w ((n+1)/2)).run x (1+i) = bs.length.testBit i := by
  have aux (t : Nat) :
      let y := (measure w t).run x
      y 0 = decide (t ≤ bs.length) ∧
      ∀ i < w, y (1+i) = (min t bs.length).testBit i := by
    induction t with
    | zero =>
      dsimp only [measure,run,evaluate,List.range_zero,List.foldl_nil]
      constructor
      · simp [constant,evaluate,literal,Pin.read]
      intro i hi
      simp [constant,evaluate,literal,Pin.read, Nat.add_comm 1 i,Nat.testBit_succ]
    | succ t ih =>
      let y := (measure w t).run x
      let z := append (w+1) y (Pin.read x ∘ pins (2*t))
      have hz : z 0 = decide (t ≤ bs.length) := by
        rw [show z 0 = y 0 from append_left (by omega : 0 < w+1)]
        exact ih.1
      have hm (j : Nat) (hj : j < w) : z (1+j) = (min t bs.length).testBit j :=
        (append_left (by omega : 1+j < w+1)).trans (ih.2 j hj)
      have hf : (decide (t ≤ bs.length) && z (w+1)) = decide (t < bs.length) := by
        by_cases ht : t ≤ bs.length
        · have ht' := h (2*t) (by omega)
          unfold stream at ht'
          rw [frame_tag bs t ht] at ht'
          simp [z,append,Pin.read,pins,ht,ht']
        · simp [ht,show ¬ t < bs.length by omega]
      have he : min t bs.length + (decide (t < bs.length)).toNat = min (t+1) bs.length := by
        by_cases ht : t < bs.length <;> simp [ht] <;> omega
      have e := measure_next z hz hm
      dsimp only at e ⊢
      rw [hf,he] at e
      simp only [measure,run,evaluate,List.range_succ,List.foldl_append,List.foldl_cons,
        List.foldl_nil]
      exact e
  have e := (aux ((n+1)/2)).2
  rwa [min_eq_right (by omega : bs.length ≤ (n+1)/2)] at e

theorem unframe_bits {n : Nat} (bs rest : List Bool) (x : Bus)
    (len : 2*bs.length+1+rest.length ≤ n)
    (h : ∀ i < n, x i = stream (frameBits bs ++ rest) i) :
    (∀ i < n, (unframe n).run x i = stream bs i) ∧
    (∀ i < n, (unframe n).run x (n+i) = stream rest i) := by
  let w := (n+1).log2+1
  have hn : n+1 < 2^w := Nat.lt_log2_self
  have hbs (i : Nat) (hi : i < 2*bs.length+1) : x i = stream (frameBits bs) i := by
    rw [h _ (by omega),stream_append,length_frameBits,append_left hi]
  let z := append (w+1) ((measure w ((n+1)/2)).run x) x
  have hz (i : Nat) (hi : i < w) : z (1+i) = bs.length.testBit i :=
    (append_left (by omega : 1+i < w+1)).trans (measure_bit w bs x (by omega) hbs i hi)
  let r := append n (fun i => if 2*i+1 < n then Pin.input (w+1+2*i+1) else .lit false)
    (pins 1)
  let a := via r (padded n w)
  let splitAt := pair 1 (constant 1) (wire 1)
  let b := seq (pair n (wire (w+1)) splitAt) (shiftRight n w)
  have run_eq : (unframe n).run x = append n (a.run z) (b.run z) := by
    unfold unframe
    dsimp only
    rw [bind_run,pair_run]
    rfl
  constructor
  · intro i hi
    rw [run_eq,append_left hi]
    unfold a
    rw [via_run,padded_bit _ (by omega : bs.length < 2^w) _ i hi]
    · by_cases hl : i < bs.length
      · have e := frame_get bs i
        rw [encodeTuple_cons,encodeTuple_nil,List.append_nil] at e
        rw [ite_eq_left hl,Function.comp_apply]
        simp only [r,append_left hi,ite_eq_left (by omega : 2*i+1<n),Pin.read,z,
          Nat.add_assoc (w+1) (2*i) 1,append_right,hbs _ (by omega : 2*i+1<2*bs.length+1)]
        exact e
      · rw [ite_eq_right hl,stream_after (by omega)]
    · intro j hj
      simp only [Function.comp_apply,r,append_right,pins,Pin.read,hz _ hj]
  intro i hi
  rw [run_eq,append_right]
  unfold b
  rw [seq_run,pair_run,shift_bit _ (by omega : 2*bs.length+1 < 2^w) _ i hi]
  · split
    · rename_i ht
      rw [append_left ht,wire_at]
      unfold z
      rw [append_right,h _ ht,stream_append,length_frameBits,Nat.add_comm i,append_right]
    · exact (stream_after (by omega)).symm
  intro j hj
  rw [append_right]
  unfold splitAt
  rw [pair_run,constant_run,wire_run]
  cases j with
  | zero =>
    rw [append_left (by decide : 0 < 1)]
    simp [Nat.testBit_zero]
  | succ j =>
    have e : (2*bs.length+1)/2 = bs.length := by omega
    rw [Nat.add_comm j 1,append_right,Nat.add_comm 1 j,Nat.testBit_succ,e,Nat.add_comm j 1,hz j (by omega)]

end SigabaNeo.Circuit.Direct.Block
