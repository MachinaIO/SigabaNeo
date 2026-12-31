import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainderSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Instructions 163 to 180 and 904 to 906 of raw_matrix_mul_kernel

One term of the inner product: two 32-bit residues are multiplied and added to the
128-bit accumulator that registers 61 and 62 hold as two 64-bit words. Register 91
counts the terms since the last reduction, register 58 is the loop index and register
10 its bound.

| lines | instructions |
| --- | --- |
| 163..166 | the 64-bit product and the test of the batch length |
| 167..171 | the low word and its carry |
| 172..177 | the high word |
| 178..180 | the term count, which stays below the batch length |
| 904..906 | the loop index and the back edge |

The sum of the two low words can exceed 64 bits, so register 151 is followed in the
machine state itself rather than in the symbolic registers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {ρ A : SymRegs}

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-! ## Words -/

private theorem widen (x : UInt64) : (AluOp.cvt 128 64 false).apply [x.toNat] = x.toNat := by
  have := x.toNat_lt
  change x.toNat % 2^64 % 2^128 = _
  omega

private theorem shorten (x : UInt64) : (AluOp.cvt 64 128 false).apply [x.toNat] = x.toNat := by
  have := x.toNat_lt
  change x.toNat % 2^128 % 2^64 = _
  omega

private theorem add128 {p q : ℕ} (h : p + q < 2^64) :
    (AluOp.add 128).apply [(u p).toNat,(u q).toNat] = (u (p+q)).toNat := by
  change ((u p).toNat + (u q).toNat) % 2^128 = _
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt h]
  omega

private theorem noCarry (x : UInt64) :
    (AluOp.setp .ge 128 false).apply [x.toNat,18446744073709551616] = (0:UInt64).toNat := by
  have := x.toNat_lt
  change (if Cmp.on .ge 128 false x.toNat (2^64) then 1 else 0) = 0
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split <;> omega

private theorem carry {m : ℕ} (lt : m < 2^128) :
    (AluOp.setp .ge 128 false).apply [m,18446744073709551616] =
      (if 2^64 ≤ m then (1 : UInt64) else 0).toNat := by
  by_cases hm : 2^64 ≤ m
  · rw [ite_eq_left hm]
    change (if Cmp.on .ge 128 false m (2^64) then 1 else 0) = 1
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split <;> omega
  · rw [ite_eq_right hm]
    change (if Cmp.on .ge 128 false m (2^64) then 1 else 0) = 0
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split <;> omega

private theorem carry_word {m : ℕ} (hm : m < 2^65) :
    (if 2^64 ≤ m then (1 : UInt64) else 0) = u (m / 2^64) := by
  split_ifs with h
  · rw [show m / 2^64 = 1 from by omega]
    rfl
  · rw [show m / 2^64 = 0 from by omega]
    rfl

private theorem absent {r : ℕ} (keep : ∀ x ∈ ρ, x.1 ≠ r) : look ρ r = none := by
  cases h : look ρ r with
  | none => rfl
  | some v => exact absurd rfl (keep _ (Roots.look_mem h))

/-! ## Steps -/

/-- Keep the registers `B` of the front `F` together with every later
register that `F` does not write. -/
private theorem narrow {F B : SymRegs} {ok : ℕ → Bool} (h : Abs s pc (F ++ ρ))
    (live : Live F B) (cover : F.all (fun x => ok x.1 || (look B x.1).isSome) = true)
    (keep : ∀ x ∈ ρ, ok x.1 = false) : Abs s pc (B ++ ρ) :=
  h.sub fun r v hv => by
    rw [Roots.look_append] at hv ⊢
    cases hb : look B r with
    | some y =>
      rw [hb] at hv
      cases hv
      rw [live.sub _ _ hb]
      rfl
    | none =>
      rw [hb] at hv
      have held : look ρ r = some v := hv
      cases hf : look F r with
      | none => exact hv
      | some y =>
        have c := List.all_eq_true.mp cover _ (Roots.look_mem hf)
        have k := keep _ (Roots.look_mem held)
        simp [hb,k] at c

/-- A 128-bit comparison with `2^64` of a register that holds one word. -/
private theorem clearStep {x : UInt64} {src dst : Reg} (h : Abs s pc (A ++ ρ))
    (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.setp .ge 128 false) dst
      [.reg src,.imm 18446744073709551616]))
    (hr : look (A ++ ρ) src = some x) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) (((dst,0)::A) ++ ρ) := by
  apply aluStep h hc hi rfl [x.toNat,18446744073709551616] _ rfl 0 (noCarry x)
  simp [TState.val,h.2.2 _ _ hr]

/-- The 128-bit sum of two words in register `d`, its carry out of 64 bits in `c`
and its low word in `e`. The sum itself need not fit a symbolic register, so `d`
leaves the register list. -/
theorem wideSum {d c e p q : Reg} {x y : UInt64} (h : Abs s pc (A ++ ρ))
    (hc : (P.env t).code = C)
    (h₀ : C[pc]? = some (none,.alu (.add 128) d [.reg p,.reg q]))
    (h₁ : C[pc+1]? = some (none,.alu (.setp .ge 128 false) c
      [.reg d,.imm 18446744073709551616]))
    (h₂ : C[pc+2]? = some (none,.alu (.cvt 64 128 false) e [.reg d]))
    (hp : look (A ++ ρ) p = some x) (hq : look (A ++ ρ) q = some y)
    (hd : look (A ++ ρ) d = none) (hcd : c ≠ d) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+3)
      (((e,u ((x.toNat + y.toNat) % 2^64))::
        (c,if 2^64 ≤ x.toNat + y.toNat then 1 else 0)::A) ++ ρ) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have r₀ : (P.env t).code[s.pc]? = some (none,.alu (.add 128) d [.reg p,.reg q]) := by
    rw [hc,h.2.1,h₀]
  have v₀ : List.mapM (s.val (P.env t)) [.reg p,.reg q] = some [x.toNat,y.toNat] := by
    simp [TState.val,h.2.2 _ _ hp,h.2.2 _ _ hq]
  have a₀ : (AluOp.add 128).apply [x.toNat,y.toNat] = x.toNat + y.toNat := by
    change (x.toNat + y.toNat) % 2^128 = _
    omega
  have l₀ : Lane P t R M N s (s.set d ((AluOp.add 128).apply [x.toNat,y.toNat])).adv blank :=
    Lane.pure (fun sc => by cases sc <;> simp [reached,r₀]) (ptx_step_alu h.1 r₀ rfl v₀ rfl)
  rw [a₀] at l₀
  have k₁ : Abs (s.set d (x.toNat + y.toNat)).adv (pc+1) (A ++ ρ) :=
    ⟨h.1,congrArg (·+1) h.2.1,fun r v hv => by
      have ne : r ≠ d := fun e => by
        rw [e,hd] at hv
        cases hv
      rw [tstate_adv_regs,tstate_set_regs_ne _ ne]
      exact h.2.2 r v hv⟩
  have r₁ : (P.env t).code[s.pc+1]? = some (none,
      .alu (.setp .ge 128 false) c [.reg d,.imm 18446744073709551616]) := by
    rw [hc,h.2.1,h₁]
  have v₁ : List.mapM ((s.set d (x.toNat + y.toNat)).adv.val (P.env t))
      [.reg d,.imm 18446744073709551616] =
        some [x.toNat + y.toNat,18446744073709551616] := by
    simp [TState.val]
  have l₁ := Lane.pure (P := P) (t := t) (R := R) (M := M) (N := N)
    (fun sc => by cases sc <;> simp [reached,r₁]) (ptx_step_alu k₁.1 r₁ rfl v₁ rfl)
  rw [carry (by omega)] at l₁
  have k₂ := k₁.set c (if 2^64 ≤ x.toNat + y.toNat then 1 else 0)
  have hv₂ : List.mapM (TState.val (P.env t) ((s.set d (x.toNat + y.toNat)).adv.set c
      (if 2^64 ≤ x.toNat + y.toNat then (1 : UInt64) else 0).toNat).adv) [.reg d] =
        some [x.toNat + y.toNat] := by
    simp [TState.val,tstate_set_regs_ne _ hcd.symm]
  obtain ⟨z,l₂,hz⟩ := aluStep (R := R) (M := M) (N := N) k₂ hc h₂ rfl _ hv₂ rfl
    (u ((x.toNat + y.toNat) % 2^64)) (by
      change (x.toNat + y.toNat) % 2^128 % 2^64 = _
      rw [toNat_ofNat_lt (Nat.mod_lt _ (by decide))]
      omega)
  exact ⟨z,l₀.before (l₁.before l₂),hz⟩

/-! ## The lines -/

/-- Lines 163 to 177: the product of two 32-bit residues joins the 128-bit
accumulator. The batch length 63 in register 56 selects the lazy reduction. -/
theorem accumulateWord (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) {a b x n i inner : ℕ} (ha : a < 2^32) (hb : b < 2^32)
    (hx : x < 2^100)
    (keep : ∀ r ∈ ρ, r.1 < 91 ∧ r.1 ≠ 58 ∧ r.1 ≠ 61 ∧ r.1 ≠ 62 ∧ r.1 ≠ 10 ∧ r.1 ≠ 56)
    (h : Abs s 163 ([(118,u a),(144,u b),(61,u (x%2^64)),(62,u (x/2^64)),(91,u n),
      (58,u i),(56,63),(10,u inner)] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 178
      ([(61,u ((x+a*b)%2^64)),(62,u ((x+a*b)/2^64)),(91,u n),(58,u i),(56,63),
        (10,u inner)] ++ ρ) := by
  have hab : a*b < 2^64 := by
    have := Nat.mul_lt_mul'' ha hb
    omega
  have m₁ : u b * u a = u (a*b) := by rw [Nat.mul_comm]; exact (UInt64.ofNat_mul b a).symm
  have m₂ : hi64 (u b) (u a) = 0 := by
    unfold hi64
    rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),Nat.mul_comm,
      Nat.div_eq_of_lt hab]
    rfl
  have tp : (u (a*b)).toNat = a*b := toNat_ofNat_lt hab
  have tx : (u (x%2^64)).toNat = x%2^64 := toNat_ofNat_lt (Nat.mod_lt _ (by decide))
  obtain ⟨_,l₁,h₁⟩ := steps (R := R) (M := M) (N := N) h hc hw 3
    [(147,0),(146,u b * u a),(145,hi64 (u b) (u a)),
      (118,u a),(144,u b),(61,u (x%2^64)),(62,u (x/2^64)),(91,u n),
      (58,u i),(56,63),(10,u inner)] rfl rfl
  rw [m₁,m₂] at h₁
  obtain ⟨_,l₂,h₂⟩ := fall (R := R) (M := M) (N := N) h₁ hc (dest := 538) rfl rfl
  obtain ⟨_,l₃,h₃⟩ := opStep (R := R) (M := M) (N := N) h₂ hc hw
    (o := .cvt 128 64 false) (dst := 149) (as := [.reg 146]) rfl [u (a*b)] rfl rfl rfl
    (u (a*b)) (widen _)
  obtain ⟨_,l₄,h₄⟩ := opStep (R := R) (M := M) (N := N) h₃ hc hw
    (o := .cvt 128 64 false) (dst := 150) (as := [.reg 61]) rfl [u (x%2^64)] rfl rfl rfl
    (u (x%2^64)) (widen _)
  obtain ⟨_,l₅,h₅⟩ := wideSum (R := R) (M := M) (N := N) h₄ hc (d := 151) (c := 148)
    (e := 61) (p := 149) (q := 150) rfl rfl rfl rfl rfl
    (by
      rw [Roots.look_append,absent (ρ := ρ) (r := 151) (fun r hr => by have := keep r hr; omega)]
      rfl)
    (by decide)
  rw [tp,tx,carry_word (by omega)] at h₅
  obtain ⟨_,l₆,h₆⟩ := opStep (R := R) (M := M) (N := N) h₅ hc hw
    (o := .cvt 128 64 false) (dst := 152) (as := [.reg 145]) rfl [0] rfl rfl rfl
    0 (widen _)
  obtain ⟨_,l₇,h₇⟩ := opStep (R := R) (M := M) (N := N) h₆ hc hw
    (o := .cvt 128 64 false) (dst := 153) (as := [.reg 62]) rfl [u (x/2^64)] rfl rfl rfl
    (u (x/2^64)) (widen _)
  have hs : x/2^64 + (a*b + x%2^64)/2^64 < 2^64 := by omega
  obtain ⟨_,l₈,h₈⟩ := opStep (R := R) (M := M) (N := N) h₇ hc hw
    (o := .add 128) (dst := 153) (as := [.reg 153,.reg 148]) rfl
    [u (x/2^64),u ((a*b + x%2^64)/2^64)] rfl rfl rfl
    (u (x/2^64 + (a*b + x%2^64)/2^64)) (add128 hs)
  obtain ⟨_,l₉,h₉⟩ := opStep (R := R) (M := M) (N := N) h₈ hc hw
    (o := .add 128) (dst := 154) (as := [.reg 152,.reg 153]) rfl
    [0,u (x/2^64 + (a*b + x%2^64)/2^64)] rfl rfl rfl
    (u (x/2^64 + (a*b + x%2^64)/2^64)) (by
      have e := add128 (p := 0) (q := x/2^64 + (a*b + x%2^64)/2^64) (by omega)
      rw [Nat.zero_add] at e
      exact e)
  obtain ⟨_,l₁₀,h₁₀⟩ := clearStep (R := R) (M := M) (N := N) h₉ hc (src := 154) (dst := 148)
    rfl rfl
  obtain ⟨z,l₁₁,h₁₁⟩ := opStep (R := R) (M := M) (N := N) h₁₀ hc hw
    (o := .cvt 64 128 false) (dst := 62) (as := [.reg 154]) rfl
    [u (x/2^64 + (a*b + x%2^64)/2^64)] rfl rfl rfl
    (u (x/2^64 + (a*b + x%2^64)/2^64)) (shorten _)
  have e₁ : (a*b + x%2^64) % 2^64 = (x + a*b) % 2^64 := by omega
  have e₂ : x/2^64 + (a*b + x%2^64)/2^64 = (x + a*b)/2^64 := by omega
  rw [e₁,e₂] at h₁₁
  refine ⟨z,l₁.before (l₂.before (l₃.before (l₄.before (l₅.before (l₆.before (l₇.before
    (l₈.before (l₉.before (l₁₀.before l₁₁))))))))),?_⟩
  exact narrow (ok := fun k => decide (91 ≤ k) || decide (k = 58) || decide (k = 61) ||
      decide (k = 62) || decide (k = 10) || decide (k = 56)) h₁₁ (by live) rfl
    (fun r hr => by
      have := keep r hr
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega)

/-- Lines 178 to 180 and 904 to 906: the term count stays below the batch length, so
no reduction runs, and the loop index advances by four. -/
theorem accumulateNext (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) {v w : UInt64} {n i inner : ℕ} (hn : n < 49)
    (hi : i < inner) (hin : inner ≤ 196)
    (keep : ∀ r ∈ ρ, r.1 < 91 ∧ r.1 ≠ 58 ∧ r.1 ≠ 61 ∧ r.1 ≠ 62 ∧ r.1 ≠ 10 ∧ r.1 ≠ 56)
    (h : Abs s 178 ([(61,v),(62,w),(91,u n),(58,u i),(56,63),(10,u inner)] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (if i+4 < inner then 97 else 907)
      ([(61,v),(62,w),(91,u (n+1)),(58,u (i+4)),(56,63),(10,u inner)] ++ ρ) := by
  have c₁ : u n + 1 = u (n+1) := (UInt64.ofNat_add n 1).symm
  have c₂ : u (n+1) ≠ 63 := fun e => by
    have k := congrArg UInt64.toNat e
    rw [toNat_ofNat_lt (by omega)] at k
    have : (63 : UInt64).toNat = 63 := rfl
    omega
  have c₃ : u i + 4 = u (i+4) := (UInt64.ofNat_add i 4).symm
  have ti : (u (i+4)).toNat = i+4 := toNat_ofNat_lt (by omega)
  have tn : (u inner).toNat = inner := toNat_ofNat_lt (by omega)
  obtain ⟨_,l₁,h₁⟩ := steps (R := R) (M := M) (N := N) h hc hw 2
    [(155,if u n + 1 = 63 then 0 else 1),(91,u n + 1),
      (61,v),(62,w),(91,u n),(58,u i),(56,63),(10,u inner)] rfl rfl
  rw [c₁,ite_eq_right c₂] at h₁
  obtain ⟨_,l₂,h₂⟩ := taken (R := R) (M := M) (N := N) h₁ hc (dest := 904) (v := 1)
    rfl rfl (by decide)
  obtain ⟨_,l₃,h₃⟩ := steps (R := R) (M := M) (N := N) h₂ hc hw 2
    [(685,if (u i + 4).toNat < (u inner).toNat then 1 else 0),(58,u i + 4),
      (155,1),(91,u (n+1)),(61,v),(62,w),(91,u n),(58,u i),(56,63),(10,u inner)] rfl rfl
  rw [c₃,ti,tn] at h₃
  have frame : ∀ r ∈ ρ, (decide (91 ≤ r.1) || decide (r.1 = 58) || decide (r.1 = 61) ||
      decide (r.1 = 62) || decide (r.1 = 10) || decide (r.1 = 56)) = false := fun r hr => by
    have := keep r hr
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
    omega
  by_cases lt : i+4 < inner
  · rw [ite_eq_left lt] at h₃ ⊢
    obtain ⟨z,l₄,h₄⟩ := taken (R := R) (M := M) (N := N) h₃ hc (dest := 97) (v := 1)
      rfl rfl (by decide)
    exact ⟨z,l₁.before (l₂.before (l₃.before l₄)),narrow (ok := fun k => decide (91 ≤ k) ||
      decide (k = 58) || decide (k = 61) || decide (k = 62) || decide (k = 10) ||
      decide (k = 56)) h₄ (by live) rfl frame⟩
  · rw [ite_eq_right lt] at h₃ ⊢
    obtain ⟨z,l₄,h₄⟩ := fall (R := R) (M := M) (N := N) h₃ hc (dest := 97) rfl rfl
    exact ⟨z,l₁.before (l₂.before (l₃.before l₄)),narrow (ok := fun k => decide (91 ≤ k) ||
      decide (k = 58) || decide (k = 61) || decide (k = 62) || decide (k = 10) ||
      decide (k = 56)) h₄ (by live) rfl frame⟩

/-- Lines 163 to 180 and 904 to 906: one term of the inner product without a
reduction. The accumulator `x` gains the product `a*b`, the term count gains one and
the loop index four. The loop continues at line 97 or leaves for line 907. -/
theorem accumulate (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) {a b x n i inner : ℕ} (ha : a < 2^32) (hb : b < 2^32)
    (hx : x < 2^100) (hn : n < 49) (hi : i < inner) (hin : inner ≤ 196)
    (keep : ∀ r ∈ ρ, r.1 < 91 ∧ r.1 ≠ 58 ∧ r.1 ≠ 61 ∧ r.1 ≠ 62 ∧ r.1 ≠ 10 ∧ r.1 ≠ 56)
    (h : Abs s 163 ([(118,u a),(144,u b),(61,u (x%2^64)),(62,u (x/2^64)),(91,u n),
      (58,u i),(56,63),(10,u inner)] ++ ρ)) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y (if i+4 < inner then 97 else 907)
      ([(61,u ((x+a*b)%2^64)),(62,u ((x+a*b)/2^64)),(91,u (n+1)),(58,u (i+4)),(56,63),
        (10,u inner)] ++ ρ) := by
  obtain ⟨z,l₁,h₁⟩ := accumulateWord (R := R) (M := M) (N := N) hc hw ha hb hx keep h
  obtain ⟨y,l₂,h₂⟩ := accumulateNext (R := R) (M := M) (N := N) hc hw hn hi hin keep h₁
  exact ⟨y,l₁.before l₂,h₂⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
