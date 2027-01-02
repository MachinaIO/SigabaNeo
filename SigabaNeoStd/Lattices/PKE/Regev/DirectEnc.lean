import SigabaNeoStd.Lattices.PKE.Regev.DirectDrivers

/-! Wire-by-wire realization of the randomized encryption interface.
No input or public matrix validity hypothesis is needed. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct Direct.Block Circuit.Ops
open Regev.Math (dim width rows noise)
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem reply_read {n w c : Nat} (y : List Bool) (h : 2*y.length+1 ≤ n)
    (j : Nat) (hj : j < c) (i : Nat) (hi : i < w) :
    (replyWords n w).run (stream (frameBits y)) (j*w+i) =
      ((chunks c w y).getD j 0).testBit i := by
  have e := (first_frame y [] (n := n) (by simpa using h)
    (stream (frameBits y)) (by simp)).1
  rw [replyWords,seq_run,seq_run,reverse_at _ j hi,chunk_read _ hj hi]
  rw [seq_run] at e
  rw [e]

theorem reverse_chunks {n w : Nat} {bs : List Bool} {x : Bus}
    (h : ∀ i < n*w, x i = stream bs i) (j : Nat) (hj : j < n) (i : Nat) (hi : i < w) :
    (reverseWords w).run x (j*w+i) = ((chunks n w bs).getD j 0).testBit i := by
  rw [reverse_at _ _ hi,chunk_read _ hj hi,h _ (word_index hj (by omega))]

namespace EncNand

def publicBits (k m w : Nat) (x : List Bool) :=
  ((extractBits x (2*k+2) (k+m*w)).drop k).take (m*w)

def message (k m w : Nat) (x : List Bool) := stream x (2*k+2*(k+m*w)+3)

def first (m d w : Nat) (y cs : List Bool) :=
  (List.range d).map fun j => (sumRange m fun i =>
    (stream cs i).toNat * (chunks (m*d) w y).getD (i*d+j) 0) % 2^w

def last (k m w : Nat) (x cs : List Bool) :=
  ((sumRange m fun i => (stream cs i).toNat * (chunks m w (publicBits k m w x)).getD i 0)
    + (message k m w x).toNat * (2^w/2)) % 2^w

theorem read_public {k m w : Nat} (x : List Bool) (i : Nat) (hi : i < m*w) :
    stream x (2*k+2+2*(k+i)) = stream (publicBits k m w x) i := by
  rw [publicBits,stream_take,ite_eq_left hi,stream_drop]
  simp [stream,extractBits,List.getD,hi]

theorem message_value (x : List Bool) (i : Nat) :
    (((chunks (i+2) 1 x).drop i).take 1).headD 0 = (stream x i).toNat := by
  rw [← wordOne (i+2) x i (by omega)]
  rw [List.headD_eq_getD]
  simp [List.getD]

private theorem core_words (w d : Nat) (u : List Nat) (v : Nat) (h : u.length = d) :
    let ct := fit (d*w) (bitsToNats (unchunk w u)) ++ fit w (bitsToNats (unchunk w [v]))
    let out := bitsToNats (frameBits (natsToBits (fit (d*w+w) ct)))
    Program.wordOf [(out,1)] = frameBits (unchunk w (u ++ [v])) := by
  dsimp only
  rw [fit_of_length (by simp [h] : (bitsToNats (unchunk w u)).length = d*w),
    fit_of_length (by simp : (bitsToNats (unchunk w [v])).length = w),
    bitsToNats_append,wordOf_single,flatMap_bitsBE_one_bitsToNats,fit_of_length (by simp [h]),
    natsToBits_bitsToNats]
  simp only [unchunk,List.flatMap_append]

theorem output (k : Nat) (x y cs : List Bool) :
    encOutput k x y cs = frameBits (unchunk (width k)
      (first (rows k) (dim k) (width k) y cs ++ [last k (rows k) (width k) x cs])) := by
  let m := rows k
  let d := dim k
  let w := width k
  have sums (a : Nat → Nat) :
      (sumRange m fun i => (chunks m 1 cs).getD i 0 * a i) =
      (sumRange m fun i => (stream cs i).toNat * a i) := by
    unfold sumRange
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [wordOne m cs i (List.mem_range.mp hi)]
  unfold encOutput
  dsimp only
  rw [core_words _ _ _ _ (by simp)]
  have hu (j : Nat) := sums (fun i => (chunks (m*d) w y).getD (i*d+j) 0)
  have hv := sums (fun i => (chunks m w (publicBits k m w x)).getD i 0)
  have he := message_value x (2*k+2*(k+m*w)+3)
  simp only [first,last,message,publicBits,m,d,w] at hu hv he ⊢
  simp only [hu,hv,he]

def Ready (k m d w : Nat) (x y cs : List Bool) (z : Bus) : Prop :=
  (∀ j < m*d, ∀ i < w, z (j*w+i) = ((chunks (m*d) w y).getD j 0).testBit i) ∧
  (∀ j < m, ∀ i < w, z (m*d*w+(j*w+i)) =
    ((chunks m w (publicBits k m w x)).getD j 0).testBit i) ∧
  z (m*d*w+m*w) = message k m w x ∧
  ∀ j < m, z (m*d*w+m*w+1+j) = stream cs j

theorem ready (k m d w : Nat) (x y : List Bool) (rs : Replies) (hr : rs.length = m) :
    let bs := encodeTuple ([x,y] ++ coinFrames rs)
    Ready k m d w x y (rs.map coinValue)
      ((encData (coinValue 0) k m d w bs.length).run (stream bs)) := by
  let bs := encodeTuple ([x,y] ++ coinFrames rs)
  let len := bs.length - 3*m
  let input := seq (window 0 len) (unframe len)
  let u := input.run (stream bs)
  have hb : bs = (frameBits x ++ frameBits y) ++ encodeTuple (coinFrames rs) := by
    unfold bs
    rw [encoded_append]
    simp only [encodeTuple_cons,encodeTuple_nil,List.append_nil]
  have hl : len = (frameBits x ++ frameBits y).length := by
    unfold len
    rw [hb,List.length_append,coin_length,hr,Nat.add_sub_cancel]
  have hxy := first_frame x (frameBits y) (n := len)
    (by simp [hl]) ((window 0 len).run (stream bs))
    (by rw [hb,hl,prefix_window];simp)
  simp only [seq_run] at hxy
  have hx : (window 0 len).run u = stream x := hxy.1
  have hy : (window len len).run u = stream (frameBits y) := hxy.2
  have hbnd : 2*y.length+1 ≤ len := by simp [hl]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj i hi
    have a := word_index hj hi
    unfold encData
    dsimp only
    rw [pair_run,append_left (by omega),seq_run,pair_run,append_left a,seq_run]
    change (replyWords len w).run ((window len len).run u) _ = _
    rw [hy,reply_read _ hbnd j hj i hi]
  · intro j hj i hi
    have a := word_index hj hi
    unfold encData
    dsimp only
    rw [pair_run,append_left (by omega),seq_run,pair_run,append_right,seq_run,pair_run,
      append_left a,via_run]
    change (reverseWords w).run (Pin.read ((window 0 len).run u) ∘ _) _ = _
    rw [hx]
    exact reverse_chunks (fun t ht => read_public x t ht) j hj i hi
  · unfold encData
    dsimp only
    rw [pair_run,append_left (Nat.lt_succ_self _),seq_run,pair_run,append_right,seq_run,pair_run,
      append,ite_eq_right (by omega),Nat.sub_self]
    change (wire _).run ((window 0 len).run u) 0 = _
    rw [hx]
    rfl
  · intro j hj
    unfold encData
    dsimp only
    rw [pair_run,append_right]
    exact suffix_bit [x,y] rs m j hr hj

theorem result {k m d w : Nat} {x y cs : List Bool} {z : Bus} (h : Ready k m d w x y cs z) :
    ∀ t < d*w+w, (encResult m d w).run z t =
      stream (unchunk w (first m d w y cs ++ [last k m w x cs])) t := by
  let off := m*d*w+m*w+1
  let a := fun i j => (chunks (m*d) w y).getD (i*d+j) 0
  let b := fun i => (chunks m w (publicBits k m w x)).getD i 0
  let r := stream cs
  let u := via (append (m*d*w) (pins 0) (pins off)) (tMatVec m d w)
  let v := via (append (m*w) (pins (m*d*w)) (append m (pins off) (pins (off-1)))) (maskDot m w)
  have hu (j : Nat) (hj : j < d) (i : Nat) (hi : i < w) :
      u.run z (j*w+i) = (sumRange m fun t => (r t).toNat * a t j).testBit i := by
    unfold u
    rw [via_run]
    apply tMatVec_bit a r _ _ _ _ hj _ hi
    · intro t ht l hl p hp
      have e := word_index ht hl
      simp only [Function.comp_apply,append_left (word_index e hp),pins,Pin.read,Nat.zero_add]
      exact h.1 _ e _ hp
    · intro t ht
      simp only [Function.comp_apply,append_right,pins,Pin.read]
      exact h.2.2.2 t ht
  have hv (i : Nat) (hi : i < w) : v.run z i = (last k m w x cs).testBit i := by
    unfold v last
    rw [via_run,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    apply maskDot_bit b r (message k m w x) _ _ _ _ i hi
    · intro j hj t ht
      simp only [Function.comp_apply,append_left (word_index hj ht),pins,Pin.read]
      exact h.2.1 _ hj _ ht
    · intro j hj
      simp only [Function.comp_apply,append_right,append_left hj,pins,Pin.read]
      exact h.2.2.2 j hj
    · rw [Function.comp_apply,append_right,append,ite_eq_right (by omega),Nat.sub_self]
      simp only [pins,Pin.read,off,Nat.add_zero,Nat.add_sub_cancel]
      exact h.2.2.1
  rw [← Nat.succ_mul]
  change ∀ t < (d+1)*w, (reverseWords w).run (append (d*w) (u.run z) (v.run z)) t = _
  apply reverse_read (by simp [first])
  intro j hj i hi
  by_cases e : j < d
  · rw [append_left (word_index e hi),hu j e i hi]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [first,e])]
    simp [first,e,Nat.testBit_mod_two_pow,hi,a,r]
  · have ej : j = d := by omega
    subst j
    rw [append_right,hv i hi]
    simp [List.getD,first]

end EncNand

theorem encDriver_correct (k : Nat) :
    (encDriver (coinValue 0) k).controller.Implements (prog k "Enc") := by
  apply enc_phases_correct
  intro x y rs hr
  rw [EncNand.output]
  apply terminal_emits _ _ _ _ (by simp [EncNand.first,Nat.succ_mul])
  simp only [seq_run]
  apply frame_read (by simp [EncNand.first,Nat.succ_mul])
  exact EncNand.result (EncNand.ready k _ _ _ x y rs hr)

end SigabaNeo.Lattices.PKE.Regev
