import PE.ExpLUT.Practical.Reliability.CalendarRegression

/-! Strided calendar reads, checked integer bounds and in-place MSB decoding. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

/-- `Input::read` requests a rectangle of words at address `first`.
The store callback returns a contiguous buffer with the stride gaps removed. -/
structure Read where
  first : ℕ
  stride : ℕ
  width : ℕ
  count : ℕ

namespace Read

def guard (d : Read) (limit : ℕ) :=
  0 < d.width ∧ 0 < d.count ∧ d.width ≤ d.stride ∧ d.first < limit ∧
  d.width ≤ limit-d.first ∧ d.count-1 ≤ (limit-d.first-d.width)/d.stride

def fits (d : Read) (limit : ℕ) :=
  0 < d.width ∧ 0 < d.count ∧ d.width ≤ d.stride ∧
  d.first + (d.count-1)*d.stride + d.width ≤ limit

variable {d : Read} {limit : ℕ}

/-- The division test is precisely the final word bound, even for a
single record and an arbitrarily large stride. -/
theorem guard_iff : d.guard limit ↔ d.fits limit := by
  constructor
  · rintro ⟨hw,hn,hs,hf,hl,h⟩
    rw [Nat.le_div_iff_mul_le (hw.trans_le hs)] at h
    exact ⟨hw,hn,hs,by omega⟩
  · rintro ⟨hw,hn,hs,h⟩
    refine ⟨hw,hn,hs,by omega,by omega,?_⟩
    rw [Nat.le_div_iff_mul_le (hw.trans_le hs)]
    omega

abbrev Index (d : Read) := Fin d.count × Fin d.width

def word (d : Read) (x : d.Index) := d.first+x.1.val*d.stride+x.2.val

theorem inside (h : d.guard limit) (x : d.Index) : d.word x < limit := by
  have he := (guard_iff.mp h).2.2.2
  have hi := Nat.mul_le_mul_right d.stride (show x.1.val ≤ d.count-1 by omega)
  unfold word
  omega

theorem ordered (h : d.guard limit) (x y : d.Index) (hi : x.1 < y.1) :
    d.word x < d.word y := by
  have he := h.2.2.1
  have hh := Nat.mul_le_mul_right d.stride (show x.1.val+1 ≤ y.1.val from hi)
  rw [Nat.succ_mul] at hh
  unfold word
  omega

theorem separated (h : d.guard limit) : Function.Injective d.word := by
  intro x y he
  rcases lt_trichotomy x.1 y.1 with hxy | hxy | hxy
  · exact (ne_of_lt (ordered h x y hxy) he).elim
  · apply Prod.ext hxy
    rw [word,word,hxy] at he
    exact Fin.ext (Nat.add_left_cancel he)
  · exact (ne_of_lt (ordered h y x hxy) he.symm).elim

theorem packed_size (h : d.guard limit) : d.count*d.width ≤ limit := by
  have he := (guard_iff.mp h).2.2.2
  have hh := Nat.mul_le_mul_left (d.count-1) h.2.2.1
  have hg : (d.count-1)*d.width+d.width = d.count*d.width := by
    rw [← Nat.succ_mul,show (d.count-1).succ = d.count from Nat.sub_add_cancel h.2.1]
  omega

theorem no_wrap (h : d.guard limit) (hl : limit*8 < 2^64)
    (x : d.Index) (byte : Fin 8) :
    x.1.val*d.stride < 2^64 ∧ d.first+x.1.val*d.stride < 2^64 ∧
    d.word x < 2^64 ∧ (x.1.val*d.width+x.2.val)*8+byte.val < 8*d.width*d.count ∧
    8*d.width*d.count < 2^64 := by
  have hw := inside h x
  have hs := packed_size h
  have hh := Nat.mul_le_mul_right d.width (show x.1.val+1 ≤ d.count from x.1.isLt)
  rw [Nat.succ_mul] at hh
  rw [show 8*d.width*d.count = d.count*d.width*8 by ring]
  unfold word at *
  omega

/-- A buffer of 8-byte records can be decoded in place in increasing order. -/
theorem unread (i j : ℕ) (h : i < j) (a b : Fin 8) :
    8*i+a.val < 8*j+b.val := by omega

end Read

def bytesMSB (l : List UInt8) := l.flatMap fun a => msbBits 8 a.toNat

def assemble (l : List UInt8) : UInt64 :=
  l.foldl (fun x a => (x <<< 8) ||| a.toUInt64) 0

theorem append_bits (a b : List Bool) :
    ofMSB (a ++ b) = ofMSB a * 2^b.length + ofMSB b := by
  induction b using List.reverseRecOn with
  | nil => simp [ofMSB]
  | append_singleton b x ih =>
    rw [← List.append_assoc,ofMSB_snoc,ofMSB_snoc,ih,List.length_append,
      List.length_singleton,pow_succ]
    ring

theorem byte_length (l : List UInt8) : (bytesMSB l).length = l.length*8 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [bytesMSB,List.flatMap_cons,List.length_append,length_msbBits,
      ← bytesMSB,ih,List.length_cons]
    omega

/-- The actual UInt64 shift and OR loop agrees with the logical tape.
The shift never drops a bit for any prefix of a word. -/
theorem assemble_eq (l : List UInt8) (h : l.length ≤ 8) :
    (assemble l).toNat = ofMSB (bytesMSB l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append,List.length_singleton] at h
    have hw := ofMSB_lt (bytesMSB l)
    rw [byte_length] at hw
    have hh := hw.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show l.length*8 ≤ 56 by omega))
    have he : bytesMSB (l ++ [x]) = bytesMSB l ++ msbBits 8 x.toNat := by
      simp [bytesMSB]
    have hg : assemble (l ++ [x]) = (assemble l <<< 8) ||| x.toUInt64 := by
      simp [assemble]
    rw [he,hg,append_bits,length_msbBits,ofMSB_msbBits,Nat.mod_eq_of_lt x.toNat_lt,
      UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt8.toNat_toUInt64,
      show (8:UInt64).toNat % 64 = 8 by rfl,ih (by omega)]
    have hc : ofMSB (bytesMSB l) <<< 8 < 2^64 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [Nat.mod_eq_of_lt hc,← Nat.shiftLeft_add_eq_or_of_lt x.toNat_lt,Nat.shiftLeft_eq]

/-- Given the immutable bytes at the logical word addresses, every
accepted gather returns the corresponding 64 bits in MSB order. -/
theorem read_exact {limit} (d : Read) (h : d.guard limit)
    (xs : Fin limit → Fin 8 → UInt8) (i : d.Index) :
    let l := List.ofFn (xs ⟨d.word i,Read.inside h i⟩)
    (bytesMSB l).length = 64 ∧ (assemble l).toNat = ofMSB (bytesMSB l) := by
  dsimp only
  exact ⟨by rw [byte_length,List.length_ofFn],assemble_eq _ (by simp)⟩

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
