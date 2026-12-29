import SigabaNeoStd.Circuit.Direct.Compiler.Output
import SigabaNeoStd.Circuit.Direct.Frames

/-! Decode an initial word and a variable-length prefix of random
answers. Keep the transcript count on wires shared by every draw. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block Ops
set_option autoImplicit false

abbrev Shapes := List (Nat × Nat)
def capacity : Shapes → Nat
  | [] => 0
  | (m,w) :: _ => m*w

def counterWidth (n : Nat) := (n+1).log2+1

def prepare (flip : Bool) (n cap : Nat) : Block :=
  let d := counterWidth n
  let len := seq (measure d ((n+1)/2)) (seq (wire 1) (limit d cap))
  let bits := seq (unframe n) (pair n (wire 0) (seq (wire n) (suffix flip n (3*n))))
  pair d (Frames.count n d) (pair d len bits)

def cursor (n : Nat) : Cursor :=
  let d := counterWidth n
  ⟨d,pins 0,1,pins (d+(d+n))⟩

def initial (n : Nat) : Shapes → List Row
  | [] => []
  | (m,w) :: rest =>
    let d := counterWidth n
    let raw := append n (pins (d+d)) (literal 0)
    let word : Row := ⟨m,w,fun j i => raw (j*w+(w-1-i))⟩
    let len := append d (pins d) (literal 0)
    word :: rest.map fun (c,v) => ⟨c,v,fun j => if j=0 then len else literal 0⟩

theorem prepare_ok (bs : List Bool) (rs : Replies) (cap : Nat) :
    let src := encodeTuple ([bs] ++ coinFrames rs)
    let n := src.length
    let d := counterWidth n
    let y := (prepare (coinValue 0) n cap).run (stream src)
    (cursor n).Live y rs ∧
    (∀ i < n, y (d+(d+i)) = stream bs i) ∧
    ∀ i < d, y (d+i) = (min bs.length cap).testBit i := by
  let src := encodeTuple ([bs] ++ coinFrames rs)
  let n := src.length
  let d := counterWidth n
  let x := stream src
  let rest := encodeTuple (coinFrames rs)
  have e : src = frameBits bs ++ rest := rfl
  have hn : n = 2*bs.length+1+rest.length := by
    unfold n; rw [e,List.length_append,length_frameBits]
  have hr : rest.length = 3*rs.length := coin_length rs
  have hd : n+1 < 2^d := Nat.lt_log2_self
  have huv := unframe_bits bs rest x (n := n) (by omega) (fun _ _ => rfl)
  have hm := measure_bit d bs x (n := n) (by omega) (by
    intro i hi
    unfold x
    rw [e,stream_append,length_frameBits,append_left hi])
  let y := (prepare (coinValue 0) n cap).run x
  change (cursor n).Live y rs ∧ (∀ i < n, y (d+(d+i)) = _) ∧ ∀ i < d, y (d+i) = _
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · change 1+rs.length < 2^d
    omega
  · intro i hi
    change i < d at hi
    have h := Frames.count_bit ([bs] ++ coinFrames rs) d i hi
    rw [List.length_append,List.length_singleton] at h
    simp only [coinFrames,List.length_map] at h
    change y (0+i) = (1+rs.length).testBit i
    unfold y prepare
    dsimp only
    rw [Nat.zero_add,pair_run,append_left hi]
    exact h
  · intro i hi
    change y (d+(d+n)+i) = _
    unfold y prepare
    dsimp only
    rw [Nat.add_assoc,Nat.add_assoc, pair_run,append_right,pair_run,append_right,seq_run,
      pair_run,append_right,seq_run]
    let z := (wire n).run ((unframe n).run x)
    have hc : z (3*i+1) = stream rest (3*i+1) := huv.2 _ (by omega)
    change (suffix (coinValue 0) n (3*n)).run z i = _
    have hbit : z (3*i+1) = rs[i].val.testBit 0 := hc.trans (coin_at _ _ hi)
    unfold stream
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi]),Option.getD_some,
      List.getElem_map,coin_bit rs[i]]
    have hi' : i < n := by omega
    cases f : coinValue 0 <;> simp [suffix,run,evaluate,Pin.read,hi',Array.getElem?_ofFn,hbit]
  · intro i hi
    unfold y prepare
    dsimp only
    rw [pair_run,append_right,pair_run,append_right,seq_run,pair_run,append_left hi,wire_id,huv.1 i hi]
  · intro i hi
    unfold y prepare
    dsimp only
    rw [pair_run,append_right,pair_run,append_left hi,seq_run,seq_run]
    apply limit_at _ (by omega : bs.length < 2^d) _ cap i hi
    intro j hj
    rw [wire_at,hm j hj]

theorem initial_ok (shapes : Shapes) (bs : List Bool) (rs : Replies) :
    let src := encodeTuple ([bs] ++ coinFrames rs)
    let n := src.length
    let y := (prepare (coinValue 0) n (capacity shapes)).run (stream src)
    reads (initial n shapes) y = Program.wordIn shapes bs := by
  cases shapes with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨m,w⟩
    let src := encodeTuple ([bs] ++ coinFrames rs)
    let n := src.length
    let d := counterWidth n
    let y := (prepare (coinValue 0) n (m*w)).run (stream src)
    have hn : bs.length ≤ n := by simp [n,src,encodeTuple_cons];omega
    have hd : n+1 < 2^d := Nat.lt_log2_self
    have h := (prepare_ok bs rs (m*w)).2
    let raw := append n (pins (d+d)) (literal 0)
    let len := append d (pins d) (literal 0)
    let a : Row := ⟨m,w,fun j i => raw (j*w+(w-1-i))⟩
    let v := min bs.length (m*w)
    have hx (i : Nat) : Pin.read y (raw i) = stream bs i := by
      by_cases hi : i<n
      · simp only [raw,append_left hi,pins,Pin.read,Nat.add_assoc]
        exact h.1 i hi
      · simp [raw,append,hi,literal,Pin.read,stream_after (by omega : bs.length ≤ i)]
    have hl (i : Nat) : Pin.read y (len i) = v.testBit i := by
      by_cases hi : i<d
      · simp only [len,append_left hi,pins,Pin.read]
        exact h.2 i hi
      · have hv : v < 2^i := Nat.lt_of_lt_of_le (by omega : v<2^d)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [len,append,hi,literal,Pin.read,Nat.testBit_lt_two_pow hv]
    have ha : a.read y = chunks m w bs := by
      apply Row.ext_read (by simp [a])
      intro j hj
      change j < m at hj
      have hh : (chunks m w bs).getD j 0 < 2^w := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hj]),Option.getD_some]
        exact lt_of_mem_chunks (List.getElem_mem _)
      apply bits_nat hh
      intro i hi
      rw [chunk_read _ hj hi]
      exact hx _
    let lengths := fun (p : Nat × Nat) =>
      (Row.mk p.1 p.2 (fun j => if j=0 then len else literal 0)).read y
    change a.read y :: (rest.map _).map (fun r : Row => r.read y) =
      chunks m w bs :: rest.map _
    rw [ha,List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨c,b⟩ _
    change lengths (c,b) = _
    unfold lengths Row.read
    apply List.map_congr_left
    intro j _
    by_cases hj : j=0
    · simp only [Row.word,hj,↓reduceIte]
      exact (bits_eq (x := Pin.read y ∘ len) (fun i _ => hl i)).trans (bits_testBit b v)
    · simp [Row.word,hj,literal_read,bits_testBit,Nat.zero_mod]

end SigabaNeo.Circuit.Direct.Compiler
