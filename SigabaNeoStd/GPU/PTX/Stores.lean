import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.GPU.PTX.Instruction

/-! Composable PTX byte stores, in either direction. -/
namespace PtxSym
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} [Subsingleton T] [Inhabited T]
  {Q : Prog T Nat Nat Loc Reg} {WL : Loc → Prop} {s u z : TState Reg}
  {C : List PInstr} {pc : ℕ} {ρ : SymRegs} {o w : ℕ} {f : ℕ → UInt8}

def Slice (Q : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (s u : TState Reg)
    (o w : ℕ) (f : ℕ → UInt8) : Prop :=
  ∃ seg : PtxSeg Q 1 WL s u (fun l => ∃ j < w, l = .heap 6 (o+j)),
    ∀ j < w, HasWrite seg.tr 6 (o+j) (f (o+j))

theorem Abs.put (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    {a b : Src Reg} {x v : UInt64}
    (hi : C[pc]? = some (none, .st .weak (.sp .global) w a [b]))
    (ha : symSrc ρ a = some x) (hb : symSrc ρ b = some v) (hw : WritableSlice Q WL x o w)
    (hm : ∀ j < w, Val.part (.num (v.toNat % 2^(8*w))) 8 j = some (f (o+j)).toNat) :
    ∃ z, Slice Q WL s z o w f ∧ Abs z (pc+1) ρ := by
  have hp := ptx_step_st (sp := .sp .global) h.1 (by rw [hc, h.2.1]; exact hi)
    (symSrc_sound (P := Q) h ha) (symSrc_sound (P := Q) h hb) hw.1
  refine ⟨_, ⟨PtxSeg.singleWrite (numOut := 1) (by decide) hw.2 hp.1 hp.2, ?_⟩,
    h.1, congrArg (· + 1) h.2.1, h.2.2⟩
  intro j hj
  exact ⟨0, _, _, j, rfl, by simp [hj], hm j hj⟩

theorem Abs.putByte (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    {a b : Src Reg} {x : UInt64} (f : ℕ → UInt8)
    (hi : C[pc]? = some (none, .st .weak (.sp .global) 1 a [b]))
    (ha : symSrc ρ a = some x) (hb : symSrc ρ b = some (UInt64.ofNat (f o).toNat))
    (hw : WritableSlice Q WL x o 1) :
    ∃ z, Slice Q WL s z o 1 f ∧ Abs z (pc+1) ρ := by
  apply h.put hc hi ha hb hw
  intro j hj
  obtain rfl : j = 0 := by omega
  have ht := (f o).toNat_lt
  simp only [Nat.add_zero, UInt64.toNat_ofNat', Val.part, bits, Nat.mul_zero, pow_zero,
    Nat.div_one, Nat.mod_mod, Nat.mod_eq_of_lt (show (f o).toNat < 2^64 by omega)]
  change some ((f o).toNat % 256) = _
  rw [Nat.mod_eq_of_lt ht]

theorem Slice.first (h : Slice Q WL s z 0 w f) : Covers Q WL s z w f := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.weakenWritten ?_, ?_⟩
  · rintro l ⟨i,hi,rfl⟩
    exact ⟨i,hi,by rw [Nat.zero_add]⟩
  · intro i hi
    have hiw := ha i hi
    rw [Nat.zero_add] at hiw
    exact hiw

theorem Covers.before (h : Covers Q WL u z o f) (r : Reach Q WL s u []) :
    Covers Q WL s z o f := by
  obtain ⟨a,_⟩ := r
  obtain ⟨b,hb⟩ := h
  exact ⟨(a.trans b (by simp)).weakenWritten (by simp), fun i hi => HasWrite.append_right (hb i hi)⟩

theorem Covers.after (h : Covers Q WL s u o f) (r : Reach Q WL u z []) :
    Covers Q WL s z o f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,_⟩ := r
  exact ⟨(a.trans b (by simp)).weakenWritten (by simp), fun i hi => HasWrite.append_left (ha i hi)⟩

theorem Covers.append (h : Covers Q WL s u o f) (wrote : Slice Q WL u z o w f) :
    Covers Q WL s z (o+w) f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := wrote
  refine ⟨(a.trans b ?_).weakenWritten ?_, ?_⟩
  · rintro l ⟨i,hi,rfl⟩ ⟨j,_,he⟩
    injection he with _ ht; omega
  · rintro l (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> exact ⟨_, by omega, rfl⟩
  · intro i hi
    by_cases hio : i < o
    · exact HasWrite.append_left (ha i hio)
    · have hh := hb (i-o) (by omega)
      rw [Nat.add_sub_of_le (by omega : o ≤ i)] at hh
      exact HasWrite.append_right hh

theorem Covers.prepend (h : Covers Q WL u z o f) (wrote : Slice Q WL s u o w f) :
    Covers Q WL s z (o+w) f := by
  obtain ⟨a,ha⟩ := wrote
  obtain ⟨b,hb⟩ := h
  refine ⟨(a.trans b ?_).weakenWritten ?_, ?_⟩
  · rintro l ⟨i,_,rfl⟩ ⟨j,hj,he⟩
    injection he with _ ht; omega
  · rintro l (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> exact ⟨_, by omega, rfl⟩
  · intro i hi
    by_cases hio : i < o
    · exact HasWrite.append_right (hb i hio)
    · have hh := ha (i-o) (by omega)
      rw [Nat.add_sub_of_le (by omega : o ≤ i)] at hh
      exact HasWrite.append_left hh

end PtxSym
