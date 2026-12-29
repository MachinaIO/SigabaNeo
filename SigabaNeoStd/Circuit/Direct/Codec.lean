import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! Word ports and the bit-string interface of the structural compiler.
The three format conversions are pure routing, including at width zero. -/
namespace SigabaNeo.Circuit.Direct
open Block Ops Compiler
set_option autoImplicit false

def portIn (n w : Nat) (xs : List Nat) (tail : Bus) : Bus :=
  append (n*w) (values w xs) tail

theorem portIn_at {n w j i : Nat} (xs : List Nat) (tail : Bus) (hj : j < n) (hi : i < w) :
    portIn n w xs tail (j*w+i) = (xs.getD j 0).testBit i := by
  rw [portIn,append_left (word_index hj hi),values_at xs j hi]

theorem bitPort_at {n : Nat} {xs : List Nat} (tail : Bus)
    (hl : xs.length = n) (hb : ∀ a ∈ xs, a < 2) :
    ∀ i < n, portIn n 1 xs tail i = stream (natsToBits xs) i := by
  subst n
  rw [← unchunk_one hb]
  intro i hi
  simpa using (portIn_at xs tail hi (by decide : 0 < 1)).trans
    (by simpa using (unchunk_read xs hi (by decide : 0 < 1)).symm)

def portOut (n w : Nat) (x : Bus) (off : Nat := 0) :=
  (List.range n).map fun j => bits w (fun i => x (off+j*w+i))

theorem portOut_map {n w off : Nat} {x : Bus} (f : Nat → Nat)
    (h : ∀ j < n, ∀ i < w, x (off+j*w+i) = (f j).testBit i) :
    portOut n w x off = (List.range n).map fun j => f j % 2^w := by
  apply List.map_congr_left
  intro j hj
  rw [bits_eq (y := (f j).testBit) (h j (List.mem_range.mp hj)),bits_testBit]

theorem portOut_eq {n w off : Nat} {x : Bus} {xs : List Nat} (hl : xs.length = n)
    (hb : ∀ a ∈ xs, a < 2^w)
    (h : ∀ j < n, ∀ i < w, x (off+j*w+i) = (xs.getD j 0).testBit i) :
    portOut n w x off = xs := by
  apply List.ext_getElem (by simp [portOut,hl])
  intro j _ hj
  simp only [portOut,List.getElem_map,List.getElem_range]
  apply bits_nat (hb _ (List.getElem_mem hj))
  simpa [List.getD,hj] using h j (by omega)

theorem portOut_bits {n off : Nat} {x : Bus} {xs : List Bool} (hl : xs.length = n)
    (h : ∀ j < n, x (off+j) = stream xs j) : portOut n 1 x off = bitsToNats xs := by
  apply List.ext_getElem (by simp [portOut,hl])
  intro j _ hj
  have hj' : j < xs.length := by simpa using hj
  simp only [portOut,List.getElem_map,List.getElem_range,bitsToNats,List.getElem_map]
  simp [bits,h j (by omega),stream,List.getD,hj']

theorem portOut_chunks {n w : Nat} {x : Bus} (bs : List Bool)
    (h : ∀ j < n*w, x j = stream bs j) :
    portOut n w ((reverseWords w).run x) = chunks n w bs := by
  apply portOut_eq (by simp) (by simp)
  intro j hj i hi
  rw [Nat.zero_add,reverse_at _ _ hi,chunk_read bs hj hi,h _ (word_index hj (by omega))]

theorem kernel_const : HasKernel Ops.Const 2 := by
  intro ps hl
  match ps,hl with
  | [w,x],_ => exact certified_const w x

theorem kernel_uniform : HasKernel Ops.Uniform 2 := by
  intro ps hl
  match ps,hl with
  | [n,w],_ =>
    refine ⟨⟨reverseWords w,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut n w ((reverseWords w).run (stream cs))] = some [chunks n w cs]
    rw [portOut_chunks cs (fun _ _ => rfl)]

theorem kernel_pack : HasKernel Ops.Pack 2 := by
  intro ps hl
  match ps,hl with
  | [n,w],_ =>
    refine ⟨⟨reverseWords w,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨ys,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hy : ys.length = n*w ∧ ∀ a ∈ ys, a < 2 := hx.2 _ List.mem_cons_self
    change some [portOut n w ((reverseWords w).run (portIn (n*w) 1 ys (stream cs)))] =
      some [chunks n w (natsToBits ys)]
    rw [portOut_chunks _ (bitPort_at _ hy.1 hy.2)]

theorem kernel_unpack : HasKernel Ops.Unpack 2 := by
  intro ps hl
  match ps,hl with
  | [n,w],_ =>
    refine ⟨⟨reverseWords w,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨ys,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hy : ys.length = n := (hx.2 _ List.mem_cons_self).1
    change some [portOut (n*w) 1 ((reverseWords w).run (portIn n w ys (stream cs)))] =
      some [fit (n*w) (bitsToNats (unchunk w ys))]
    rw [fit_of_length (by simp [hy])]
    have h := reverse_read hy (x := portIn n w ys (stream cs))
      (fun _ hj _ hi => portIn_at ys _ hj hi)
    rw [portOut_bits (xs := unchunk w ys) (by simp [hy]) (by simpa using h)]

theorem kernel_frame : HasKernel Ops.Frame 1 := by
  intro ps hl
  obtain ⟨n,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨⟨frame n,none⟩,rfl,?_⟩
  intro xs cs hx _
  obtain ⟨ys,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
  have hy : ys.length = n ∧ ∀ a ∈ ys, a < 2 := hx.2 _ List.mem_cons_self
  change some [portOut (2*n+1) 1 ((frame n).run (portIn n 1 ys (stream cs)))] =
    some [bitsToNats (frameBits (natsToBits (fit n ys)))]
  rw [fit_of_length hy.1]
  have h := frame_read (xs := natsToBits ys) (by simp [hy.1]) (bitPort_at (stream cs) hy.1 hy.2)
  rw [portOut_bits (xs := frameBits (natsToBits ys)) (by simp [hy.1]) (by simpa using h)]

end SigabaNeo.Circuit.Direct
