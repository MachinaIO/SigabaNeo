import SigabaNeoStd.Lattices.PKE.Regev.DirectEnc
import SigabaNeoStd.Circuit.PowerOfTwo.DirectNoise

/-! The complete KeyGen transcript. The request seed, the matrix reply,
the secret and the two halves of each noise sample have disjoint slices. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct Direct.Block Circuit.Ops
open Regev.Math (dim width rows noise)
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace KeyNand

def errors (m w eta : Nat) (es : List Bool) :=
  (List.range m).map fun j => cbdValue w eta ((es.drop (j*(eta+eta))).take (eta+eta))

def body (m d w eta : Nat) (y sk es : List Bool) :=
  (List.range m).map fun j => ((errors m w eta es).getD j 0 + sumRange d fun i =>
    (chunks (m*d) w y).getD (j*d+i) 0 * (chunks d w sk).getD i 0) % 2^w

theorem output (k : Nat) (seed y sk es : List Bool) (hk : seed.length = k)
    (hs : sk.length = dim k * width k) :
    keyOutput k seed y sk es =
      frameBits (seed ++ unchunk (width k) (body (rows k) (dim k) (width k) (noise k) y sk es)) ++
      frameBits sk := by
  let b := body (rows k) (dim k) (width k) (noise k) y sk es
  let w := width k
  let d := dim k
  let m := rows k
  change Program.wordOf [(bitsToNats (frameBits (natsToBits
    (fit (k+m*w) (chunks k 1 seed ++ fit (m*w) (bitsToNats (unchunk w b)))))) ++
    bitsToNats (frameBits (natsToBits (fit (d*w) (fit (d*w) (bitsToNats
      (unchunk w (chunks d w sk))))))),1)] = _
  have hl : (bitsToNats (unchunk w b)).length = m*w := by simp [b,body,m]
  rw [wordOf_single,List.flatMap_append,flatMap_bitsBE_one_bitsToNats,
    flatMap_bitsBE_one_bitsToNats,chunks_one_of_length hk,fit_of_length hl,
    fit_of_length (by simp only [List.length_append,length_bitsToNats,hk,length_unchunk,
      b,body,List.length_map,List.length_range,m]),bitsToNats_append,natsToBits_bitsToNats,
    unchunk_chunks d w sk hs,fit_of_length (by simp),
    fit_of_length (by rw [length_bitsToNats];exact hs),natsToBits_bitsToNats]

def Ready (k m d w eta : Nat) (seed y sk es : List Bool) (z : Bus) : Prop :=
  (∀ i < k, z i = stream seed i) ∧
  (∀ j < m*d, ∀ i < w, z (k+(j*w+i)) = ((chunks (m*d) w y).getD j 0).testBit i) ∧
  (∀ j < d, ∀ i < w, z (k+m*d*w+(j*w+i)) = ((chunks d w sk).getD j 0).testBit i) ∧
  (∀ j < m, ∀ i < w, z (k+m*d*w+(d*w+(j*w+i))) = ((errors m w eta es).getD j 0).testBit i)

private theorem front (k w count : Nat) (y : List Bool) (r : Replies) (hr : r.length = k)
    (len : Nat) (hl : 3*k+2*y.length+1 ≤ len) :
    let u := stream (encodeTuple (coinFrames r) ++ frameBits y)
    let seed := suffix (coinValue 0) k (3*k)
    let a := seq (window (3*k) (len-3*k)) (replyWords (len-3*k) w)
    let z := (pair k seed a).run u
    (∀ i < k, z i = stream (r.map coinValue) i) ∧
    (∀ j < count, ∀ i < w, z (k+(j*w+i)) = ((chunks count w y).getD j 0).testBit i) := by
  have hc : (encodeTuple (coinFrames r)).length = 3*k := by rw [coin_length,hr]
  dsimp only
  rw [pair_run]
  constructor
  · intro i hi
    rw [append_left hi]
    apply suffix_at _ _ _ _ _ hr hi
    rw [Nat.sub_self,Nat.zero_add,stream_append,append_left (by omega)]
  · intro j hj i hi
    rw [append_right,seq_run,window_read (bs := frameBits y) (by rw [length_frameBits];omega)]
    · apply reply_read _ (by omega) j hj i hi
    intro t _
    rw [stream_append,hc,append_right]

private theorem back (m d w eta : Nat) (s e : Replies)
    (hs : s.length = d*w) (he : e.length = m*(eta+eta)) (ys : List (List Bool)) :
    let bs := encodeTuple (ys ++ coinFrames (s ++ e))
    let data := seq (suffix (coinValue 0) (d*w+m*(eta+eta)) bs.length)
      (pair (d*w) (reverseWords w) (seq (wire (d*w)) (cbd m w eta)))
    let z := data.run (stream bs)
    (∀ j < d, ∀ i < w, z (j*w+i) = ((chunks d w (s.map coinValue)).getD j 0).testBit i) ∧
    (∀ j < m, ∀ i < w, z (d*w+(j*w+i)) =
      ((errors m w eta (e.map coinValue)).getD j 0).testBit i) := by
  let bs := encodeTuple (ys ++ coinFrames (s ++ e))
  let u := (suffix (coinValue 0) (d*w+m*(eta+eta)) bs.length).run (stream bs)
  have whole (t : Nat) (ht : t < d*w+m*(eta+eta)) :
      u t = append (d*w) (stream (s.map coinValue)) (stream (e.map coinValue)) t := by
    have h : u t = stream ((s ++ e).map coinValue) t :=
      suffix_bit ys (s ++ e) _ t (by simp [hs,he]) ht
    rw [h,List.map_append,stream_append,List.length_map,hs]
  dsimp only
  rw [seq_run,pair_run]
  constructor
  · intro j hj i hi
    rw [append_left (word_index hj hi)]
    apply reverse_chunks _ j hj i hi
    intro t ht
    exact (whole t (by omega)).trans (append_left ht)
  · intro j hj i hi
    rw [append_right,seq_run]
    have tail (t : Nat) (ht : t < m*(eta+eta)) :
        (wire (d*w)).run u t = stream (e.map coinValue) t := by
      rw [wire_at,whole _ (by omega),append_right]
    change (cbd m w eta).run ((wire (d*w)).run u) _ = _
    rw [cbd_bit _ _ _ (e.map coinValue) _ tail j hj i hi]
    simp [errors,List.getD,hj]

theorem ready (k m d w eta : Nat) (x : List Bool) (r : Replies) (y : List Bool) (s e : Replies)
    (hr : r.length = k) (hs : s.length = d*w) (he : e.length = m*(eta+eta)) :
    let bs := encodeTuple ((([x] ++ coinFrames r) ++ [y]) ++ coinFrames (s ++ e))
    Ready k m d w eta (r.map coinValue) y (s.map coinValue) (e.map coinValue)
      ((keyData (coinValue 0) k m d w eta bs.length).run (stream bs)) := by
  let ys := ([x] ++ coinFrames r) ++ [y]
  let bs := encodeTuple (ys ++ coinFrames (s ++ e))
  let len := bs.length - 3*(d*w+m*(eta+eta))
  let tail := encodeTuple (coinFrames r) ++ frameBits y
  have hb : bs = (frameBits x ++ tail) ++ encodeTuple (coinFrames (s ++ e)) := by
    unfold bs ys tail
    rw [encoded_append,encoded_append,encoded_append]
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have hl : len = (frameBits x ++ tail).length := by
    unfold len
    rw [hb,List.length_append,coin_length,show List.length (s ++ e) = s.length + e.length from List.length_append,hs,he,Nat.add_sub_cancel]
  have hf := (first_frame x tail (n := len)
    (by simp [hl]) ((window 0 len).run (stream bs)) (by rw [hb,hl,prefix_window];simp)).2
  let input := seq (window 0 len) (seq (unframe len) (window len len))
  have hu : input.run (stream bs) = stream tail := hf
  have h0 := front k w (m*d) y r hr len (by simp [hl,tail,coin_length,hr];omega)
  have h1 := back m d w eta s e hs he ys
  let seed := suffix (coinValue 0) k (3*k)
  let a := seq (window (3*k) (len-3*k)) (replyWords (len-3*k) w)
  let fixed := seq (suffix (coinValue 0) (d*w+m*(eta+eta)) bs.length)
    (pair (d*w) (reverseWords w) (seq (wire (d*w)) (cbd m w eta)))
  change Ready _ _ _ _ _ _ _ _ _ ((pair (k+m*d*w) (seq input (pair k seed a)) fixed).run (stream bs))
  rw [pair_run,seq_run,hu]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [append_left (by omega)]
    exact h0.1 j hj
  · intro j hj i hi
    rw [append_left (Nat.add_lt_add_left (word_index hj hi) _)]
    exact h0.2 j hj i hi
  · intro j hj i hi
    rw [append_right]
    exact h1.1 j hj i hi
  · intro j hj i hi
    rw [append_right]
    exact h1.2 j hj i hi

theorem result {k m d w eta : Nat} {seed y sk es : List Bool} {z : Bus}
    (h : Ready k m d w eta seed y sk es z) (hk : seed.length = k) (hs : sk.length = d*w) :
    ∀ i < 2*(k+m*w)+2*(d*w)+2, (keyResult k m d w).run z i =
      stream (frameBits (seed ++ unchunk w (body m d w eta y sk es)) ++ frameBits sk) i := by
  let a := fun j i => (chunks (m*d) w y).getD (j*d+i) 0
  let s := fun i => (chunks d w sk).getD i 0
  let e := fun i => (errors m w eta es).getD i 0
  let b := body m d w eta y sk es
  let t := (wire k).run z
  have ha (j : Nat) (hj : j < m) (l : Nat) (hl : l < d) (i : Nat) (hi : i < w) :
      t ((j*d+l)*w+i) = (a j l).testBit i :=
    h.2.1 _ (word_index hj hl) i hi
  have hsec (j : Nat) (hj : j < d) (i : Nat) (hi : i < w) :
      t ((m*d+j)*w+i) = (s j).testBit i := by
    unfold t
    rw [wire_at,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc]
    simpa only [Nat.add_assoc] using h.2.2.1 j hj i hi
  have he (j : Nat) (hj : j < m) (i : Nat) (hi : i < w) :
      t ((m*d+d+j)*w+i) = (e j).testBit i := by
    unfold t
    rw [wire_at,Nat.add_mul,Nat.add_mul]
    simpa only [Nat.add_assoc] using h.2.2.2 j hj i hi
  have hb (j : Nat) (hj : j < m) (i : Nat) (hi : i < w) :
      (matVec m d w).run t (j*w+i) = (b.getD j 0).testBit i := by
    rw [matVec_bit a s e t ha hsec he j hj i hi]
    simp [b,body,List.getD,hj,Nat.testBit_mod_two_pow,hi,a,s,e,sumRange]
  have hl : (seed ++ unchunk w b).length = k+m*w := by simp [hk,b,body]
  have hpk := frame_read (x := append k z ((reverseWords w).run ((matVec m d w).run t))) hl
    (by
      intro i hi
      rw [stream_append,hk]
      by_cases hu : i < k
      · rw [append_left hu,append_left hu,h.1 _ hu]
      · rw [show i=k+(i-k) by omega,append_right,append_right]
        exact reverse_read (by simp [b,body]) hb _ (by omega))
  have hsk : ∀ i < d*w, (reverseWords w).run ((wire (k+m*d*w)).run z) i = stream sk i := by
    have hex := reverse_read (x := (wire (k+m*d*w)).run z) (xs := chunks d w sk)
      (n := d) (w := w) (by simp) h.2.2.1
    rwa [unchunk_chunks d w sk hs] at hex
  have hf := frame_read hs hsk
  intro i hi
  unfold keyResult
  dsimp only
  rw [pair_run,stream_append,length_frameBits,hl]
  by_cases hc : i < 2*(k+m*w)+1
  · rw [append_left hc,append_left hc]
    simp only [seq_run,pair_run,wire_id]
    exact hpk i hc
  · rw [append,ite_eq_right hc,append,ite_eq_right hc]
    exact hf _ (by omega)

end KeyNand

theorem keyDriver_correct (k : Nat) :
    (keyDriver (coinValue 0) k).controller.Implements (prog k "KeyGen") := by
  apply key_phases_correct
  intro x r y s e hr hs he
  have hc : coinFrames (s ++ e) = coinFrames s ++ coinFrames e := List.map_append
  rw [List.append_assoc _ (coinFrames s),← hc,KeyNand.output _ _ _ _ _ (by simp [hr]) (by simp [hs])]
  apply terminal_emits _ _ _ _ (by simp [hr,hs,KeyNand.body];omega)
  simp only [seq_run]
  exact KeyNand.result (KeyNand.ready k _ _ _ _ x r y s e hr hs he) (by simp [hr]) (by simp [hs])

end SigabaNeo.Lattices.PKE.Regev
