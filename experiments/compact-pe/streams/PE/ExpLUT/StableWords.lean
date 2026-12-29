import PE.ExpLUT.StableFlags

/-! # Matching the word machine to a stable selection on ring elements -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

open Dim EncRun.Blocks EncRun.Blocks.StreamRoute

variable {D : Dims} {F K : ℕ}

def masks (D : Dims) (f : ℕ → Bool) (l : List ℕ) : List Target :=
  l.flatMap (fun i => tag D (f i))

def vals (x : Mem D) (l : List ℕ) : List ℕ := l.map (fun i => (x i).val)

theorem masks_bits (D : Dims) (f : ℕ → Bool) (l : List ℕ) :
    (bits D.K (vals (fun i => flag D (f i)) l)).zip
      (bits D.K (vals (D := D) (fun _ => 1) l)) = masks D f l := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (Component.bitsBE D.K (flag D (f i)).val ++ bits D.K (vals (fun k => flag D (f k)) l)).zip
      (Component.bitsBE D.K (1 : ZMod D.q).val ++ bits D.K (vals (D := D) (fun _ => 1) l)) = _
    rw [List.zip_append (by simp [Component.length_bitsBE]),ZMod.val_one,ih]
    rfl

theorem gather_bits (D : Dims) (f : ℕ → Bool) (l : List ℕ) (x : Mem D) :
    gather (attach (masks D f l) (bits D.K (vals x l))) = bits D.K (vals x (l.filter f)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have len : (tag D (f i)).length = (Component.bitsBE D.K (x i).val).length := by
      rw [tag_length,Component.length_bitsBE]
    change gather (attach (tag D (f i) ++ masks D f l)
      (Component.bitsBE D.K (x i).val ++ bits D.K (vals x l))) = _
    have append {a b : List Target} {c d : Word} (hn : a.length = c.length) :
        attach (a++b) (c++d) = attach a c ++ attach b d := List.zipWith_append hn
    rw [append len,gather_append,gather_uniform (tag_uniform _ _) len,ih,List.filter_cons]
    split <;> rfl

def encode (D : Dims) (xs : List (ZMod D.q)) := bits D.K (xs.map ZMod.val)

theorem encode_cons (D : Dims) (a : ZMod D.q) (xs : List (ZMod D.q)) :
    encode D (a::xs) = Component.bitsBE D.K a.val ++ encode D xs := rfl

theorem zeroes (D : Dims) : Component.bitsBE D.K (0 : ZMod D.q).val = List.replicate D.K false := by
  rw [ZMod.val_zero,Component.bitsBE,← List.map_reverse]
  have h : ((List.range D.K).reverse.map (0 : ℕ).testBit) =
      List.replicate (List.range D.K).reverse.length false :=
    List.map_eq_replicate_iff.mpr (by intro i _; simp)
  simpa using h

theorem take_encode (D : Dims) (xs : List (ZMod D.q)) :
    takeD D.K (encode D xs) = Component.bitsBE D.K (xs.head?.getD 0).val := by
  cases xs with
  | nil => exact (takeD_nil _).trans (zeroes D).symm
  | cons a l =>
    rw [encode_cons,takeD_eq_take (by simp [Component.length_bitsBE]),
      List.take_append_of_le_length (by simp [Component.length_bitsBE]),
      List.take_of_length_le (by simp [Component.length_bitsBE])]
    rfl

theorem drop_encode (D : Dims) (xs : List (ZMod D.q)) :
    (encode D xs).drop D.K = encode D xs.tail := by
  cases xs with
  | nil => simp [encode,bits]
  | cons a l =>
    rw [encode_cons,List.drop_append_of_le_length (by simp [Component.length_bitsBE]),
      List.drop_eq_nil_of_le (by simp [Component.length_bitsBE]),List.nil_append]
    rfl

theorem scatter_bits (D : Dims) (g : ℕ → Bool) (l : List ℕ) (xs : List (ZMod D.q)) :
    scatter (masks D g l) (encode D xs) = encode D (expand 0 g l xs []) := by
  induction l generalizing xs with
  | nil => rfl
  | cons i l ih =>
    change scatter (tag D (g i) ++ masks D g l) _ = _
    cases eq : g i with
    | false =>
      rw [scatter_false (tag_uniform D false),tag_length,ih,expand,eq,
        ite_eq_right (by decide)]
      change _ = encode D (0 :: expand 0 g l xs [])
      rw [encode_cons,zeroes]
    | true =>
      rw [scatter_true (tag_uniform D true),tag_length,take_encode,drop_encode,ih,expand,
        eq,ite_eq_left rfl,encode_cons]

theorem machine_eq (D : Dims) (F : ℕ) (f g : ℕ → Bool) (x : Mem D) :
    let l := List.range F
    let ones := vals (D := D) (fun _ => 1) l
    routeWords F D.K (vals (fun i => flag D (g i)) l) ones (vals (fun i => flag D (f i)) l)
      ones (vals x l) = vals (route 0 F f g x) l := by
  dsimp only
  rw [routeWords,raw,← attach_zip,masks_bits,masks_bits,result,gather_bits]
  have v : bits D.K (vals x ((List.range F).filter f)) = encode D (picked F f x) := by
    simp [encode,vals,picked,Function.comp_def]
  rw [v,scatter_bits,expand_route]
  let y := route 0 F f g x
  have a : encode D ((List.range F).map y) = bits D.K (vals y (List.range F)) := by
    simp [encode,vals,Function.comp_def]
  rw [a]
  have cap : ∀ v ∈ vals y (List.range F), v < 2^D.K := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have lt := ZMod.val_lt (y i)
    unfold Dims.q at lt
    omega
  simpa only [show (vals y (List.range F)).length = F by simp [vals]] using chunks_bits _ cap

end AdvancedCryptography.ExpLUT.Arch.StableRoute
