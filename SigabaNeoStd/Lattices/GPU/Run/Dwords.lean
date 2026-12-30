import SigabaNeoStd.GPU.PTX.Block.Output
import SigabaNeoStd.GPU.PTX.Sym

namespace SigabaNeo.Lattices.GPU
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-- Little-endian uint32_t words, with truncation at the byte boundary. -/
def ofDwords (n : ℕ) (f : ℕ → UInt64) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (4*n) =>
    UInt8.ofNat (bits (low32 (f (i.val / 4))).toNat (8*(i.val % 4)) 8)⟩

@[simp] theorem ofDwords_size (n : ℕ) (f : ℕ → UInt64) :
    (ofDwords n f).size = 4*n := by simp [ofDwords,ByteArray.size]

variable {n i : ℕ} {f : ℕ → UInt64}

theorem ofDwords_byte (hi : i < n) (j : ℕ) (hj : j < 4) :
    ((ofDwords n f).data.getD (4*i+j) 0).toNat =
      bits (low32 (f i)).toNat (8*j) 8 := by
  have hb : 4*i+j < (ofDwords n f).data.size := by
    change 4*i+j < (ofDwords n f).size; simp only [ofDwords_size]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
  simp only [ofDwords,Array.getElem_ofFn, show (4*i+j)/4 = i by omega,
    show (4*i+j)%4 = j by omega,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem ofDwords_congr {g : ℕ → UInt64}
    (h : ∀ i < n, low32 (f i) = low32 (g i)) : ofDwords n f = ofDwords n g := by
  apply congrArg ByteArray.mk
  apply congrArg Array.ofFn
  funext j
  rw [h _ (by omega)]

theorem ofDwords_inj {g : ℕ → UInt64} (he : ofDwords n f = ofDwords n g)
    (hi : i < n) : low32 (f i) = low32 (g i) := by
  apply UInt64.toNat_inj.mp
  refine eq_of_bits_eight (n := 4) ?_ ?_ ?_
  · rw [low32_toNat]; exact Nat.mod_lt _ (by decide)
  · rw [low32_toNat]; exact Nat.mod_lt _ (by decide)
  intro j hj
  rw [← ofDwords_byte hi _ hj, ← ofDwords_byte hi _ hj, he]

variable {I O : ℕ} {L : PtxHeapLayout I O} {params : List UInt64}
  {ins : Fin I → ByteArray} {sizes : Fin O → ℕ} {e : Env Reg Loc} {M : Mem}

theorem read32 (v : View e M L params ins sizes) (j : Fin I)
    (inp : ins j = ofDwords n f) (hi : i < n) :
    Load e (ro O) M (.sp .global) 4 (addPtr (L.inAddrs j) (4*i)).toNat
      (low32 (f i)).toNat := by
  apply v.read j _ _ (.inl rfl) (by omega)
  · rw [inp, ofDwords_size]; omega
  · rw [low32_toNat]; exact Nat.mod_lt _ (by decide)
  · rw [inp]; exact ofDwords_byte hi

theorem write32 (v : View e M L params ins sizes) (j : Fin O)
    {outs : Fin O → ByteArray} {status : UInt32} {base : Mem}
    (out : outs j = ofDwords n f) (sz : sizes j = 4*n) (hi : i < n)
    {x : UInt64} (eq : low32 x = low32 (f i)) :
    Store e (results base status outs) (.sp .global) 4 (addPtr (L.outAddrs j) (4*i)).toNat
      x.toNat (bytes (6+j.val) (4*i) 4) := by
  apply v.store (.inl rfl) (by omega) (by omega)
  intro k hk
  rw [out,ofDwords_byte hi k hk,← eq,low32_toNat]

end SigabaNeo.Lattices.GPU
