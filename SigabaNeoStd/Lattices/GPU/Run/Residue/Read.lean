import SigabaNeoStd.Lattices.GPU.Run.Residue.Arithmetic
import SigabaNeoStd.Lattices.GPU.Decode.UniformResidue

namespace SigabaNeo.Lattices.GPU.Residue
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem kernelOk : KernelOk uniformResidue_prog.decoded uniformResidue_kernel.body
    "tfhe_uniform_residue_param_0" "tfhe_uniform_residue_param_1" "tfhe_uniform_residue_param_2"
    "tfhe_uniform_residue_param_3" "tfhe_uniform_residue_param_4" "tfhe_uniform_residue_param_5" := by
  check_abi uniformResidue_prog uniformResidue_kernel

abbrev code := uniformResidue_kernel.body

def regs (o c a : UInt64) (i : ℕ) : SymRegs :=
  [(3,a),(4,c),(5,o),(6,UInt64.ofNat i)]

private theorem extend (i : ℕ) (hi : i < 128) :
    (AluOp.cvt 64 32 true).apply [(shl32 (UInt64.ofNat i) 3).toNat] = (UInt64.ofNat (8*i)).toNat := by
  simp only [shl32, UInt64.toNat_ofNat', show (3:UInt64).toNat = 3 from rfl, Nat.shiftLeft_eq,
    AluOp.apply,toInt,ofInt, ↓reduceIte]
  rw [show Nat.min (3 % 2^32) 32 = 3 from rfl]
  split_ifs <;> omega

private theorem mask (b : ℕ) (hb : b < 256) :
    (AluOp.and 16).apply [(UInt64.ofNat b).toNat,1] = (UInt64.ofNat (b%2)).toNat := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b < 2^64), AluOp.apply,
    show b &&& 1 = b % 2 from Nat.and_two_pow_sub_one_eq_mod b 1, UInt64.toNat_ofNat']
  omega

private theorem widen (b : ℕ) :
    (AluOp.cvt 64 16 false).apply [(UInt64.ofNat (b%2)).toNat] = (UInt64.ofNat (b%2)).toNat := by
  simp only [UInt64.toNat_ofNat',AluOp.apply,Bool.false_eq_true,↓reduceIte]
  omega

private theorem insert (x y d : ℕ) (hx : x < 2^d) (hy : y < 256) (hd : d ≤ 56) :
    (AluOp.bfi 64).apply [(UInt64.ofNat x).toNat,(UInt64.ofNat y).toNat,8,(UInt64.ofNat d).toNat] =
      (UInt64.ofNat (256*x+y)).toNat := by
  have hxx := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : x < 2^64),
    Nat.mod_eq_of_lt (by omega : y < 2^64),Nat.mod_eq_of_lt (by omega : d < 2^64)]
  rw [insertByte x y d hx hy hd, Nat.mod_eq_of_lt (by omega)]; rfl

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
  {WL : Loc → Prop} {s : TState Reg} {o c a : UInt64} {i : ℕ}

omit [Subsingleton T] in
private theorem readOct (r : ByteArray) (size : r.size = 1024) (hi : i < 128)
    (load : ∀ j < r.size, RdB P WL (c + UInt64.ofNat j) (byteWord (byteAt r j)))
    (j : ℕ) (hj : j < 5) :
    RdB P WL (off (c + UInt64.ofNat (8*i)) j) (UInt64.ofNat (oct r i j)) := by
  rw [off_eq, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact load _ (by omega)

/-- Load five bytes and execute the four actual bfi.b64 instructions.
The unused top 31 bits of the eight-byte stride can be arbitrary. -/
theorem read (r : ByteArray) (size : r.size = 1024) (hi : i < 128)
    (hc : (P.env default).code = code)
    (load : ∀ j < r.size, RdB P WL (c + UInt64.ofNat j) (byteWord (byteAt r j)))
    (h : Abs s 7 (regs o c a i)) :
    ∃ z, Reach P WL s z [] ∧ Abs z 21 ((20,UInt64.ofNat (draw33 r i))::regs o c a i) := by
  have rd := readOct r size hi load
  let addr := c + UInt64.ofNat (8*i)
  let u := oct r i
  have h4 : u 4 % 2 < 2^8 := by omega
  have h3 : 256 * (u 4 % 2) + u 3 < 2^56 := by have := oct_lt r i 3; unfold u; omega
  have h2 : 256 * (256 * (u 4 % 2) + u 3) + u 2 < 2^56 := by
    have := oct_lt r i 3; have := oct_lt r i 2; unfold u; omega
  have h1 : 256 * (256 * (256 * (u 4 % 2) + u 3) + u 2) + u 1 < 2^56 := by
    have := oct_lt r i 3; have := oct_lt r i 2; have := oct_lt r i 1; unfold u; omega
  obtain ⟨_,r₀,h₀⟩ := h.block (WL := WL) hc 1 [] ((7,shl32 (UInt64.ofNat i) 3)::regs o c a i)
    rfl (by live)
  obtain ⟨_,r₁,h₁⟩ := h₀.op (WL := WL) hc rfl rfl rfl rfl _ (extend i hi)
  obtain ⟨_,r₂,h₂⟩ := h₁.block hc 2 [UInt64.ofNat (u 4)]
    ((10,UInt64.ofNat (u 4))::(9,addr)::regs o c a i) rfl ⟨rd 4 (by decide),by live⟩
  obtain ⟨_,r₃,h₃⟩ := h₂.op (WL := WL) hc rfl rfl rfl rfl _ (mask _ (oct_lt r i 4))
  obtain ⟨_,r₄,h₄⟩ := h₃.block hc 1 [UInt64.ofNat (u 3)]
    ((12,UInt64.ofNat (u 3))::(11,UInt64.ofNat (u 4 % 2))::(9,addr)::regs o c a i) rfl
    ⟨rd 3 (by decide),by live⟩
  obtain ⟨_,r₅,h₅⟩ := h₄.op (WL := WL) hc rfl rfl rfl rfl _ (widen (u 4))
  obtain ⟨_,r₆,h₆⟩ := h₅.op (WL := WL) hc rfl rfl rfl rfl _
    (insert _ _ 8 h4 (oct_lt r i 3) (by decide))
  obtain ⟨_,r₇,h₇⟩ := h₆.block hc 1 [UInt64.ofNat (u 2)]
    ((15,UInt64.ofNat (u 2))::(14,UInt64.ofNat (256*(u 4%2)+u 3))::(9,addr)::regs o c a i)
    rfl ⟨rd 2 (by decide),by live⟩
  obtain ⟨_,r₈,h₈⟩ := h₇.op (WL := WL) hc rfl rfl rfl rfl _
    (insert _ _ 56 h3 (oct_lt r i 2) (by decide))
  obtain ⟨_,r₉,h₉⟩ := h₈.block hc 1 [UInt64.ofNat (u 1)]
    ((17,UInt64.ofNat (u 1))::(16,UInt64.ofNat (256*(256*(u 4%2)+u 3)+u 2))::(9,addr)::
      regs o c a i) rfl ⟨rd 1 (by decide),by live⟩
  obtain ⟨_,r₁₀,h₁₀⟩ := h₉.op (WL := WL) hc rfl rfl rfl rfl _
    (insert _ _ 56 h2 (oct_lt r i 1) (by decide))
  obtain ⟨_,r₁₁,h₁₁⟩ := h₁₀.block hc 1 [UInt64.ofNat (u 0)]
    ((19,UInt64.ofNat (u 0))::(18,UInt64.ofNat (256*(256*(256*(u 4%2)+u 3)+u 2)+u 1))::
      regs o c a i) rfl ⟨rd 0 (by decide),by live⟩
  obtain ⟨z,r₁₂,h₁₂⟩ := h₁₁.op (WL := WL) hc rfl rfl rfl rfl _
    (insert _ _ 56 h1 (oct_lt r i 0) (by decide))
  refine ⟨z,r₀.andThen (r₁.andThen (r₂.andThen (r₃.andThen (r₄.andThen (r₅.andThen
    (r₆.andThen (r₇.andThen (r₈.andThen (r₉.andThen (r₁₀.andThen (r₁₁.andThen r₁₂))))))))))),?_⟩
  rw [← draw33_bytes _ _ (by omega)]
  exact h₁₂.sub (Live.sub (by live))

end SigabaNeo.Lattices.GPU.Residue
