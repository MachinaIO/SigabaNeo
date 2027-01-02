import SigabaNeoStd.GPU.PTX.Block.Output
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.GPU.PTX.Sym

/-! Little-endian word transfers through the input and output descriptors
of a parallel kernel. -/
namespace PtxSym
open PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-- `N` little-endian words. -/
def ofWords (N : ℕ) (f : ℕ → UInt64) : ByteArray :=
  ⟨Array.ofFn fun o : Fin (8 * N) =>
    ((f (o.val / 8) >>> UInt64.ofNat (8 * (o.val % 8))) &&& 0xFF).toUInt8⟩

theorem ofWords_size (N : ℕ) (f : ℕ → UInt64) : (ofWords N f).size = 8 * N := by
  simp [ofWords, ByteArray.size]

theorem ofWords_get (N : ℕ) (f : ℕ → UInt64) (o : ℕ) (ho : o < (ofWords N f).data.size) :
    (ofWords N f).data[o] = ((f (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8 := by
  simp only [ofWords, Array.getElem_ofFn]

theorem ofWords_eq {N q : ℕ} {f : ℕ → UInt64} (y : Fin N → ZMod q)
    (h : ∀ i : Fin N, f i.val = UInt64.ofNat (y i).val) : ofWords N f = encodeU64Vec y := by
  refine congrArg ByteArray.mk (congrArg Array.ofFn (funext fun o => ?_))
  rw [h ⟨o.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩]

theorem wordAt_encode {N q : ℕ} (v : Fin N → ZMod q) (i : Fin N) :
    wordAt (encodeU64Vec v) i.val = UInt64.ofNat (v i).val := by
  unfold wordAt
  rw [readU64LE_encodeU64Vec]
  rfl

theorem shl_ofNat {k s : ℕ} (hs : s < 64) (hk : k * 2 ^ s < 2 ^ 64) :
    shl64 (UInt64.ofNat k) (UInt64.ofNat s) = UInt64.ofNat (k * 2 ^ s) := by
  have h : k ≤ k * 2 ^ s := Nat.le_mul_of_pos_right k (by positivity)
  unfold shl64
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
    show Nat.min s 64 = s from Nat.min_eq_left (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hk]

variable {n i j : ℕ}

theorem ofWords_byte (v : ℕ → UInt64) (hi : i < n) (hj : j < 8) :
    ((ofWords n v).data.getD (8*i+j) 0).toNat = bits (v i).toNat (8*j) 8 := by
  have h : 8*i+j < (ofWords n v).data.size := by
    change 8*i+j < (ofWords n v).size
    rw [ofWords_size]
    omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some,
      ofWords_get,show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]
  rw [← UInt8.toNat_toUInt64]
  exact u64_byte_extract_toNat _ j hj

variable {I O : ℕ} {L : PtxHeapLayout I O} {params : List UInt64}
  {ins : Fin I → ByteArray} {sizes : Fin O → ℕ} {e : Env Reg Loc} {M : Mem}

theorem write64 (v : View e M L params ins sizes) (a : Fin O)
    {outs : Fin O → ByteArray} {status : UInt32} {base : Mem} {f : ℕ → UInt64}
    (out : outs a = ofWords n f) (sz : sizes a = 8*n) (hi : i < n) :
    Store e (results base status outs) (.sp .global) 8 (addPtr (L.outAddrs a) (8*i)).toNat
      (f i).toNat (bytes (6+a.val) (8*i) 8) := by
  apply v.store (.inr rfl) (by omega) (by omega)
  intro k hk
  rw [out,ofWords_byte f hi hk,Nat.mod_eq_of_lt (f i).toNat_lt]

/-- Little-endian uint32_t words, with truncation at the byte boundary. -/
def ofDwords (n : ℕ) (f : ℕ → UInt64) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (4*n) =>
    UInt8.ofNat (bits (low32 (f (i.val / 4))).toNat (8*(i.val % 4)) 8)⟩

@[simp] theorem ofDwords_size (n : ℕ) (f : ℕ → UInt64) :
    (ofDwords n f).size = 4*n := by simp [ofDwords,ByteArray.size]

variable {f : ℕ → UInt64}

theorem ofDwords_byte (hi : i < n) (j : ℕ) (hj : j < 4) :
    ((ofDwords n f).data.getD (4*i+j) 0).toNat =
      bits (low32 (f i)).toNat (8*j) 8 := by
  have hb : 4*i+j < (ofDwords n f).data.size := by
    change 4*i+j < (ofDwords n f).size; simp only [ofDwords_size]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
  simp only [ofDwords,Array.getElem_ofFn, show (4*i+j)/4 = i by omega,
    show (4*i+j)%4 = j by omega,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem read32 (v : View e M L params ins sizes) (j : Fin I)
    (inp : ins j = ofDwords n f) (hi : i < n) :
    Load e (ro O) M (.sp .global) 4 (addPtr (L.inAddrs j) (4*i)).toNat
      (low32 (f i)).toNat := by
  apply v.read j _ _ (.inl rfl) (by omega)
  · rw [inp, ofDwords_size]; omega
  · rw [low32_toNat]; exact Nat.mod_lt _ (by decide)
  · rw [inp]; exact ofDwords_byte hi

end PtxSym
