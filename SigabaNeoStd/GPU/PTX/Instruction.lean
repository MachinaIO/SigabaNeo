import SigabaNeoStd.GPU.PTX.Sym

/-! One concrete instruction between symbolically executed basic blocks. -/
namespace PtxSym
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} [Subsingleton T] [Inhabited T]
  {Q : Prog T Nat Nat Loc Reg} {WL : Loc → Prop} {s : TState Reg}
  {C : List PInstr} {pc : ℕ} {ρ : SymRegs}

theorem Abs.op (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    {o : AluOp} {dst : Reg} {srcs : List (Src Reg)}
    (hi : C[pc]? = some (none, .alu o dst srcs))
    {xs : List UInt64} (hxs : symSrcs ρ srcs = some xs)
    (ha : srcs.length = o.arity) (hu : o.unspec (xs.map UInt64.toNat) = none)
    (v : UInt64) (hv : o.apply (xs.map UInt64.toNat) = v.toNat) :
    ∃ s', Reach Q WL s s' [] ∧ Abs s' (pc+1) ((dst,v)::ρ) := by
  have hm := (symSrcs_sound (P := Q) h hxs).1
  exact ⟨_, .ofSeg (PtxSeg.alu h.1 (by rw [hc, h.2.1]; exact hi) ha hm hu hv), h.set _ _⟩

/-- Byte load at an address computed by a signed displacement. -/
theorem Abs.loadPrev (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    {dst r : Reg} {a x : UInt64}
    (hi : C[pc]? = some (none, .ld .weak (.sp .global) 1 [dst] (.disp r 64 (-1))))
    (ha : look ρ r = some a) (hr : RdB Q WL (a - 1) x) :
    ∃ z, Reach Q WL s z [] ∧ Abs z (pc+1) ((dst,x)::ρ) := by
  obtain ⟨k,o,b,he,hn,hb,rfl⟩ := hr
  have hv : s.val (Q.env default) (.disp r 64 (-1)) = some (a-1).toNat := by
    rw [tstate_val_disp, h.2.2 _ _ ha]
    change some (ofInt 64 ((a.toNat : ℤ) - ((1 : UInt64).toNat : ℤ))) = _
    rw [ofInt_sub_u64]
  refine ⟨_, .ofSeg (PtxSeg.ldHeap8 h.1 (by rw [hc,h.2.1]; exact hi) hv he hn hb), ?_⟩
  have v := h.set dst (UInt64.ofNat b.toNat)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)] at v
  exact v

end PtxSym
