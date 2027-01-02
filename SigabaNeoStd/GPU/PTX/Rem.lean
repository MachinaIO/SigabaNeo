import SigabaNeoStd.GPU.PTX.Alu
import SigabaNeoStd.GPU.PTX.ArithmeticLimb

/-! The 27-instruction Granlund-Montgomery remainder sequence used
by the RNS kernels implements the word operations in PtxSym.remU128NormLimb. -/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- Register assignment for the 27-instruction branchless `rem_u128_norm` PTX block. -/
structure RemPtxRegs where
  rU0 : Reg
  rU1 : Reg
  rD : Reg
  rV : Reg
  rS : Reg
  t0 : Reg
  t1 : Reg
  t2 : Reg
  t3 : Reg
  t4 : Reg
  t5 : Reg
  t6 : Reg
  t7 : Reg
  t8 : Reg
  t9 : Reg
  t10 : Reg
  t11 : Reg
  t12 : Reg
  t13 : Reg
  t14 : Reg
  t15 : Reg
  t16 : Reg
  t17 : Reg
  t18 : Reg
  t19 : Reg
  t20 : Reg
  t21 : Reg
  t22 : Reg
  t23 : Reg
  t24 : Reg
  t25 : Reg
  t26 : Reg
  swapSumLo : Bool := false
  swapQHi1 : Bool := false

/-- List of all 27 destination registers written by `rem_u128_norm`. -/
def RemPtxRegs.written (R : RemPtxRegs) : List Reg :=
  [R.t0, R.t1, R.t2, R.t3, R.t4, R.t5, R.t6, R.t7, R.t8, R.t9,
   R.t10, R.t11, R.t12, R.t13, R.t14, R.t15, R.t16, R.t17, R.t18, R.t19,
   R.t20, R.t21, R.t22, R.t23, R.t24, R.t25, R.t26]

/-- The 27 exact Lachesis instructions of `rem_u128_norm` (supporting both commutative `add` operand orders). -/
def RemPtxRegs.instrs (R : RemPtxRegs) : List (Guard Reg × Instr Reg) := [
  (none, .alu (.mulLo 64) R.t0 [.reg R.rU1, .reg R.rV]),
  (none, .alu (.mulHi 64 false) R.t1 [.reg R.rU1, .reg R.rV]),
  (none, .alu (.add 64) R.t2 (if R.swapSumLo then [.reg R.rU0, .reg R.t0] else [.reg R.t0, .reg R.rU0])),
  (none, .alu (.setp .lt 64 false) R.t3 (if R.swapSumLo then [.reg R.t2, .reg R.rU0] else [.reg R.t2, .reg R.t0])),
  (none, .alu .selp R.t4 [.imm 1, .imm 0, .reg R.t3]),
  (none, .alu (.add 64) R.t5 (if R.swapQHi1 then [.reg R.rU1, .reg R.t1] else [.reg R.t1, .reg R.rU1])),
  (none, .alu (.add 64) R.t6 [.reg R.t5, .reg R.t4]),
  (none, .alu (.mulLo 64) R.t7 [.reg R.t6, .reg R.rD]),
  (none, .alu (.mulHi 64 false) R.t8 [.reg R.t6, .reg R.rD]),
  (none, .alu (.setp .lt 64 false) R.t9 [.reg R.rU0, .reg R.t7]),
  (none, .alu (.sub 64) R.t10 [.reg R.rU0, .reg R.t7]),
  (none, .alu (.sub 64) R.t11 [.reg R.rU1, .reg R.t8]),
  (none, .alu .selp R.t12 [.imm 18446744073709551615, .imm 0, .reg R.t9]),
  (none, .alu (.add 64) R.t13 [.reg R.t11, .reg R.t12]),
  (none, .alu (.setp .ne 64 true) R.t14 [.reg R.t13, .imm 0]),
  (none, .alu (.setp .ge 64 false) R.t15 [.reg R.t10, .reg R.rD]),
  (none, .alu (.or 1) R.t16 [.reg R.t15, .reg R.t14]),
  (none, .alu .selp R.t17 [.reg R.rD, .imm 0, .reg R.t16]),
  (none, .alu (.setp .lt 64 false) R.t18 [.reg R.t10, .reg R.t17]),
  (none, .alu .selp R.t19 [.imm 1, .imm 0, .reg R.t18]),
  (none, .alu (.sub 64) R.t20 [.reg R.t10, .reg R.t17]),
  (none, .alu (.setp .ne 64 true) R.t21 [.reg R.t13, .reg R.t19]),
  (none, .alu (.setp .ge 64 false) R.t22 [.reg R.t20, .reg R.rD]),
  (none, .alu (.or 1) R.t23 [.reg R.t22, .reg R.t21]),
  (none, .alu .selp R.t24 [.reg R.rD, .imm 0, .reg R.t23]),
  (none, .alu (.sub 64) R.t25 [.reg R.t20, .reg R.t24]),
  (none, .alu (.shr 64 false) R.t26 [.reg R.t25, .reg R.rS])
]

/-- Sufficient disjointness condition on register assignments (trivially discharged by `decide`). -/
def RemPtxRegs.valid (R : RemPtxRegs) : Bool :=
  R.written.Nodup &&
  !R.written.contains R.rU0 &&
  !R.written.contains R.rU1 &&
  !R.written.contains R.rD &&
  !R.written.contains R.rV &&
  !R.written.contains R.rS

/-- Helper: adding `2^64 - 1` modulo `2^64` equals subtracting `1` modulo `2^64`. -/
private theorem u64_add_max_eq_sub_one (x : UInt64) :
    x + (18446744073709551615 : UInt64) = x - 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  have hmax : (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [hmax, h1]
  exact congrArg (· % 2 ^ 64) (by omega)

/-- Helper: `(a - b) != 0` iff `a.toNat ≠ b.toNat` in `UInt64`. -/
private theorem u64_sub_ne_zero_iff (a b : UInt64) :
    ((a - b) != 0) = decide (a.toNat ≠ b.toNat) := by
  by_cases h : a.toNat = b.toNat
  · have hab : a = b := UInt64.toNat_inj.mp h
    subst hab; simp
  · have hab : a ≠ b := fun heq => h (congrArg UInt64.toNat heq)
    have hsub : a - b ≠ 0 := by
      intro h0
      have := congrArg UInt64.toNat h0
      rw [UInt64.toNat_sub] at this
      have ha := a.toNat_lt; have hb := b.toNat_lt
      by_cases hlt : a.toNat < b.toNat
      · have h1 : 2 ^ 64 - b.toNat + a.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1] at this; simp at this; omega
      · have h1 : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
    simp [h, bne_iff_ne, hsub]

/-- Exact final `TState` produced by executing the 27 `rem_u128_norm` instructions. -/
def RemPtxRegs.endState (R : RemPtxRegs) (u1 u0 s d v : UInt64) (st : TState Reg) : TState Reg :=
  let qLo := UInt64.ofNat (u1.toNat * v.toNat)
  let qHi := UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64)
  let sumLo := qLo + u0
  let carryB : Bool := decide (sumLo.toNat < qLo.toNat)
  let carry : UInt64 := if carryB then 1 else 0
  let qHi1 := qHi + u1
  let qEst := qHi1 + carry
  let pLo := UInt64.ofNat (qEst.toNat * d.toNat)
  let pHi := UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)
  let b0B : Bool := decide (u0.toNat < pLo.toNat)
  let rLo0 := u0 - pLo
  let tHi0 := u1 - pHi
  let tM1 : UInt64 := if b0B then (18446744073709551615 : UInt64) else 0
  let rHi0 := tHi0 + tM1
  let pHiNe0 : Bool := decide (rHi0.toNat ≠ 0)
  let pGe0 : Bool := decide (d.toNat ≤ rLo0.toNat)
  let ge1 : Bool := pGe0 || pHiNe0
  let sub1 : UInt64 := if ge1 then d else 0
  let b1B : Bool := decide (rLo0.toNat < sub1.toNat)
  let b1 : UInt64 := if b1B then 1 else 0
  let rLo1 := rLo0 - sub1
  let pHiNe1 : Bool := decide (rHi0.toNat ≠ b1.toNat)
  let pGe1 : Bool := decide (d.toNat ≤ rLo1.toNat)
  let ge2 : Bool := pGe1 || pHiNe1
  let sub2 : UInt64 := if ge2 then d else 0
  let rLo2 := rLo1 - sub2
  let out := rLo2 >>> (s &&& 63)
  let st := (st.set R.t0 qLo.toNat).adv
  let st := (st.set R.t1 qHi.toNat).adv
  let st := (st.set R.t2 sumLo.toNat).adv
  let st := (st.set R.t3 (if carryB then 1 else 0)).adv
  let st := (st.set R.t4 carry.toNat).adv
  let st := (st.set R.t5 qHi1.toNat).adv
  let st := (st.set R.t6 qEst.toNat).adv
  let st := (st.set R.t7 pLo.toNat).adv
  let st := (st.set R.t8 pHi.toNat).adv
  let st := (st.set R.t9 (if b0B then 1 else 0)).adv
  let st := (st.set R.t10 rLo0.toNat).adv
  let st := (st.set R.t11 tHi0.toNat).adv
  let st := (st.set R.t12 tM1.toNat).adv
  let st := (st.set R.t13 rHi0.toNat).adv
  let st := (st.set R.t14 (if pHiNe0 then 1 else 0)).adv
  let st := (st.set R.t15 (if pGe0 then 1 else 0)).adv
  let st := (st.set R.t16 (if ge1 then 1 else 0)).adv
  let st := (st.set R.t17 sub1.toNat).adv
  let st := (st.set R.t18 (if b1B then 1 else 0)).adv
  let st := (st.set R.t19 b1.toNat).adv
  let st := (st.set R.t20 rLo1.toNat).adv
  let st := (st.set R.t21 (if pHiNe1 then 1 else 0)).adv
  let st := (st.set R.t22 (if pGe1 then 1 else 0)).adv
  let st := (st.set R.t23 (if ge2 then 1 else 0)).adv
  let st := (st.set R.t24 sub2.toNat).adv
  let st := (st.set R.t25 rLo2.toNat).adv
  (st.set R.t26 out.toNat).adv

theorem RemPtxRegs.endState_out (R : RemPtxRegs) (u1 u0 s d v : UInt64) (st : TState Reg) :
    (R.endState u1 u0 s d v st).regs R.t26 = some (remU128NormLimb u1 u0 s d v).toNat := by
  unfold RemPtxRegs.endState remU128NormLimb
  dsimp only
  simp only [tstate_adv_regs, tstate_set_regs_eq]
  apply congrArg (fun x : UInt64 => some x.toNat)
  have h1 : ∀ (a : UInt64) (c : Bool),
      a + (if c then (18446744073709551615 : UInt64) else 0) = a - (if c then 1 else 0) := by
    intro a c; cases c
    · simp
    · simpa using u64_add_max_eq_sub_one a
  have h2 : ∀ (x : UInt64), (x != 0) = decide (x.toNat ≠ 0) := by
    intro x
    by_cases hx : x.toNat = 0
    · have : x = 0 := UInt64.toNat_inj.mp hx
      subst this; simp
    · have : x ≠ 0 := fun h => hx (congrArg UInt64.toNat h)
      simp [hx, bne_iff_ne, this]
  have h3 : ∀ (a b : UInt64), (a - b != 0) = decide (a.toNat ≠ b.toNat) := u64_sub_ne_zero_iff
  have hAux : ∀ (rLo0 rHi0 d' s' : UInt64),
      let ge1a := decide (d'.toNat ≤ rLo0.toNat) || decide (rHi0.toNat ≠ 0)
      let sub1a := if ge1a then d' else 0
      let b1a : UInt64 := if decide (rLo0.toNat < sub1a.toNat) then 1 else 0
      let rLo1a := rLo0 - sub1a
      let ge2a := decide (d'.toNat ≤ rLo1a.toNat) || decide (rHi0.toNat ≠ b1a.toNat)
      let sub2a := if ge2a then d' else 0
      let ge1b := (rHi0 != 0) || decide (d'.toNat ≤ rLo0.toNat)
      let sub1b := if ge1b then d' else 0
      let b1b : UInt64 := if rLo0.toNat < sub1b.toNat then 1 else 0
      let rLo1b := rLo0 - sub1b
      let rHi1b := rHi0 - b1b
      let ge2b := (rHi1b != 0) || decide (d'.toNat ≤ rLo1b.toNat)
      let sub2b := if ge2b then d' else 0
      (rLo1a - sub2a) >>> s' = (rLo1b - sub2b) >>> s' := by
    intro rLo0 rHi0 d' s'
    dsimp only
    have hg1 : (decide (d'.toNat ≤ rLo0.toNat) || decide (rHi0.toNat ≠ 0)) =
        ((rHi0 != 0) || decide (d'.toNat ≤ rLo0.toNat)) := by
      rw [h2, Bool.or_comm]
    rw [hg1]
    set sub1 := if (rHi0 != 0) || decide (d'.toNat ≤ rLo0.toNat) then d' else 0
    have hb1 : (if decide (rLo0.toNat < sub1.toNat) = true then (1 : UInt64) else 0) =
        (if rLo0.toNat < sub1.toNat then 1 else 0) := by simp
    rw [hb1]
    set b1 : UInt64 := if rLo0.toNat < sub1.toNat then 1 else 0
    have hg2 : (decide (d'.toNat ≤ (rLo0 - sub1).toNat) || decide (rHi0.toNat ≠ b1.toNat)) =
        (((rHi0 - b1) != 0) || decide (d'.toNat ≤ (rLo0 - sub1).toNat)) := by
      rw [h3, Bool.or_comm]
    rw [hg2]
  have hcb : (if decide ((UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat < (UInt64.ofNat (u1.toNat * v.toNat)).toNat) = true then (1 : UInt64) else 0) =
      (if (UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat < (UInt64.ofNat (u1.toNat * v.toNat)).toNat then 1 else 0) := by simp
  rw [hcb, h1]
  have hb0 : (if decide (u0.toNat < (UInt64.ofNat ((UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64) + u1 +
      if (UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat < (UInt64.ofNat (u1.toNat * v.toNat)).toNat then 1 else 0).toNat * d.toNat)).toNat) = true then (1 : UInt64) else 0) =
      (if u0.toNat < (UInt64.ofNat ((UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64) + u1 +
      if (UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat < (UInt64.ofNat (u1.toNat * v.toNat)).toNat then 1 else 0).toNat * d.toNat)).toNat then 1 else 0) := by simp
  rw [hb0]
  exact hAux _ _ d (s &&& 63)

theorem RemPtxRegs.endState_pc (R : RemPtxRegs) (u1 u0 s d v : UInt64) (st : TState Reg) :
    (R.endState u1 u0 s d v st).pc = st.pc + 27 := by
  unfold RemPtxRegs.endState; dsimp only; simp only [tstate_adv_pc, tstate_set_pc]

theorem RemPtxRegs.endState_fault (R : RemPtxRegs) (u1 u0 s d v : UInt64) (st : TState Reg) :
    (R.endState u1 u0 s d v st).fault = st.fault := by
  unfold RemPtxRegs.endState; dsimp only; simp only [tstate_adv_fault, tstate_set_fault]

theorem RemPtxRegs.endState_reg_other (R : RemPtxRegs) (u1 u0 s d v : UInt64) (st : TState Reg)
    {r : Reg} (hr : r ∉ R.written) :
    (R.endState u1 u0 s d v st).regs r = st.regs r := by
  simp only [RemPtxRegs.written, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hr
  unfold RemPtxRegs.endState; dsimp only
  simp only [tstate_adv_regs,
    tstate_set_regs_ne _ h26, tstate_set_regs_ne _ h25, tstate_set_regs_ne _ h24,
    tstate_set_regs_ne _ h23, tstate_set_regs_ne _ h22, tstate_set_regs_ne _ h21,
    tstate_set_regs_ne _ h20, tstate_set_regs_ne _ h19, tstate_set_regs_ne _ h18,
    tstate_set_regs_ne _ h17, tstate_set_regs_ne _ h16, tstate_set_regs_ne _ h15,
    tstate_set_regs_ne _ h14, tstate_set_regs_ne _ h13, tstate_set_regs_ne _ h12,
    tstate_set_regs_ne _ h11, tstate_set_regs_ne _ h10, tstate_set_regs_ne _ h9,
    tstate_set_regs_ne _ h8, tstate_set_regs_ne _ h7, tstate_set_regs_ne _ h6,
    tstate_set_regs_ne _ h5, tstate_set_regs_ne _ h4, tstate_set_regs_ne _ h3,
    tstate_set_regs_ne _ h2, tstate_set_regs_ne _ h1, tstate_set_regs_ne _ h0]

/-- **Universal 27-instruction `PtxSeg` builder for `rem_u128_norm`!** -/
def PtxSeg.remU128Norm {T : Type} [Subsingleton T] [Inhabited T]
    {P : Prog T Nat Nat Loc Reg} {numOut : ℕ} {writeLocs : Loc → Prop} {pc0 : ℕ}
    (R : RemPtxRegs) (hVal : R.valid = true)
    (hBody : ∀ i (hi : i < 27),
      (P.env default).code[pc0 + i]? = some (R.instrs[i]'(by simp [RemPtxRegs.instrs]; exact hi)))
    {st : TState Reg} {u1 u0 s d v : UInt64}
    (hFlt : st.fault = false) (hPc : st.pc = pc0)
    (hU0 : st.regs R.rU0 = some u0.toNat) (hU1 : st.regs R.rU1 = some u1.toNat)
    (hD : st.regs R.rD = some d.toNat) (hV : st.regs R.rV = some v.toNat)
    (hS : st.regs R.rS = some (s &&& 63).toNat) :
    PtxSeg P numOut writeLocs st (R.endState u1 u0 s d v st) (fun _ => False) := by
  have hV' := hVal
  simp only [RemPtxRegs.valid, Bool.and_eq_true, Bool.not_eq_true'] at hV'
  obtain ⟨⟨⟨⟨⟨hNodup, hU0c⟩, hU1c⟩, hDc⟩, hVc⟩, hSc⟩ := hV'
  have hNotOfContains : ∀ {r : Reg}, R.written.contains r = false → r ∉ R.written := fun {r} hc hm => by
    have : R.written.contains r = true := List.contains_iff_mem.mpr hm
    rw [hc] at this; exact Bool.false_ne_true this
  have hU0Not : R.rU0 ∉ R.written := hNotOfContains hU0c
  have hU1Not : R.rU1 ∉ R.written := hNotOfContains hU1c
  have hDNot : R.rD ∉ R.written := hNotOfContains hDc
  have hVNot : R.rV ∉ R.written := hNotOfContains hVc
  have hSNot : R.rS ∉ R.written := hNotOfContains hSc
  have hNeOf : ∀ {i j : ℕ} (hi : i < 27) (hj : j < 27), i ≠ j →
      R.written[i]'(by simp [RemPtxRegs.written]; exact hi) ≠
      R.written[j]'(by simp [RemPtxRegs.written]; exact hj) := fun hi hj hne => by
    have hnd : R.written.Nodup := by simpa using hNodup
    exact fun h => hne ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hNotMem : ∀ {r : Reg} (hr : r ∉ R.written) {i : ℕ} (hi : i < 27),
      r ≠ R.written[i]'(by simp [RemPtxRegs.written]; exact hi) := fun {r} hr {i} hi h =>
    hr (h ▸ List.getElem_mem _)
  have hMulHiToNat : ∀ (a b : UInt64), (UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := fun a b => by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.toNat_lt b.toNat_lt))
  let qLo := UInt64.ofNat (u1.toNat * v.toNat)
  let qHi := UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64)
  let sumLo := qLo + u0
  let carryB : Bool := decide (sumLo.toNat < qLo.toNat)
  let carry : UInt64 := if carryB then 1 else 0
  let qHi1 := qHi + u1
  let qEst := qHi1 + carry
  let pLo := UInt64.ofNat (qEst.toNat * d.toNat)
  let pHi := UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)
  let b0B : Bool := decide (u0.toNat < pLo.toNat)
  let rLo0 := u0 - pLo
  let tHi0 := u1 - pHi
  let tM1 : UInt64 := if b0B then (18446744073709551615 : UInt64) else 0
  let rHi0 := tHi0 + tM1
  let pHiNe0 : Bool := decide (rHi0.toNat ≠ 0)
  let pGe0 : Bool := decide (d.toNat ≤ rLo0.toNat)
  let ge1 : Bool := pGe0 || pHiNe0
  let sub1 : UInt64 := if ge1 then d else 0
  let b1B : Bool := decide (rLo0.toNat < sub1.toNat)
  let b1 : UInt64 := if b1B then 1 else 0
  let rLo1 := rLo0 - sub1
  let pHiNe1 : Bool := decide (rHi0.toNat ≠ b1.toNat)
  let pGe1 : Bool := decide (d.toNat ≤ rLo1.toNat)
  let ge2 : Bool := pGe1 || pHiNe1
  let sub2 : UInt64 := if ge2 then d else 0
  let rLo2 := rLo1 - sub2
  let out := rLo2 >>> (s &&& 63)
  let s0 := (st.set R.t0 qLo.toNat).adv
  let s1 := (s0.set R.t1 qHi.toNat).adv
  let s2 := (s1.set R.t2 sumLo.toNat).adv
  let s3 := (s2.set R.t3 (if carryB then 1 else 0)).adv
  let s4 := (s3.set R.t4 carry.toNat).adv
  let s5 := (s4.set R.t5 qHi1.toNat).adv
  let s6 := (s5.set R.t6 qEst.toNat).adv
  let s7 := (s6.set R.t7 pLo.toNat).adv
  let s8 := (s7.set R.t8 pHi.toNat).adv
  let s9 := (s8.set R.t9 (if b0B then 1 else 0)).adv
  let s10 := (s9.set R.t10 rLo0.toNat).adv
  let s11 := (s10.set R.t11 tHi0.toNat).adv
  let s12 := (s11.set R.t12 tM1.toNat).adv
  let s13 := (s12.set R.t13 rHi0.toNat).adv
  let s14 := (s13.set R.t14 (if pHiNe0 then 1 else 0)).adv
  let s15 := (s14.set R.t15 (if pGe0 then 1 else 0)).adv
  let s16 := (s15.set R.t16 (if ge1 then 1 else 0)).adv
  let s17 := (s16.set R.t17 sub1.toNat).adv
  let s18 := (s17.set R.t18 (if b1B then 1 else 0)).adv
  let s19 := (s18.set R.t19 b1.toNat).adv
  let s20 := (s19.set R.t20 rLo1.toNat).adv
  let s21 := (s20.set R.t21 (if pHiNe1 then 1 else 0)).adv
  let s22 := (s21.set R.t22 (if pGe1 then 1 else 0)).adv
  let s23 := (s22.set R.t23 (if ge2 then 1 else 0)).adv
  let s24 := (s23.set R.t24 sub2.toNat).adv
  let s25 := (s24.set R.t25 rLo2.toNat).adv
  let s26 := (s25.set R.t26 out.toNat).adv
  have seg0 : PtxSeg P numOut writeLocs st s0 (fun _ => False) :=
    PtxSeg.alu hFlt (by simpa [hPc, RemPtxRegs.instrs] using hBody 0 (by decide)) rfl
      (by simp [tstate_val_reg, hU1, hV]; try rfl) rfl (by simpa [qLo] using alu_mulLo_u64 u1 v)
  have seg1 : PtxSeg P numOut writeLocs s0 s1 (fun _ => False) :=
    PtxSeg.alu (by simp [s0, hFlt]) (by simpa [s0, hPc, RemPtxRegs.instrs] using hBody 1 (by decide)) rfl
      (by simp [tstate_val_reg, s0,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 0) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hVNot (i := 0) (by decide)), hU1, hV]; try rfl)
      rfl (by rw [hMulHiToNat]; exact alu_mulHi_u64 u1 v)
  have hCarrySymm : ∀ (a b : UInt64),
      ((a + b).toNat < b.toNat) ↔ ((a + b).toNat < a.toNat) := fun a b => by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    rw [UInt64.toNat_add]
    by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
    · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        have hsp : a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have seg2 : PtxSeg P numOut writeLocs s1 s2 (fun _ => False) := by
    cases hsw : R.swapSumLo
    · exact PtxSeg.alu (by simp [s1, s0, hFlt]) (by simpa [s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 2 (by decide)) rfl
        (by simp [tstate_val_reg, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 0) (j := 1) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 1) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 0) (by decide)), hU0]; try rfl)
        rfl (by simpa [sumLo] using alu_add_u64 qLo u0)
    · exact PtxSeg.alu (by simp [s1, s0, hFlt]) (by simpa [s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 2 (by decide)) rfl
        (by simp [tstate_val_reg, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 0) (j := 1) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 1) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 0) (by decide)), hU0]; try rfl)
        rfl (by rw [alu_add_u64, UInt64.add_comm])
  have seg3 : PtxSeg P numOut writeLocs s2 s3 (fun _ => False) := by
    cases hsw : R.swapSumLo
    · exact PtxSeg.alu (by simp [s2, s1, s0, hFlt]) (by simpa [s2, s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 3 (by decide)) rfl
        (by simp [tstate_val_reg, s2, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 0) (j := 2) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 0) (j := 1) (by decide) (by decide) (by decide))]; try rfl)
        rfl (by simpa [carryB] using alu_setp_lt_u64 sumLo qLo)
    · exact PtxSeg.alu (by simp [s2, s1, s0, hFlt]) (by simpa [s2, s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 3 (by decide)) rfl
        (by simp [tstate_val_reg, s2, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 2) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 1) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 0) (by decide)), hU0]; try rfl)
        rfl (by
          rw [alu_setp_lt_u64 sumLo u0]
          dsimp only [carryB, sumLo]
          have hiff := hCarrySymm qLo u0
          by_cases h : (qLo + u0).toNat < u0.toNat
          · have h2 : (qLo + u0).toNat < qLo.toNat := hiff.mp h
            simp only [h, h2, decide_true, ↓reduceIte]
          · have h2 : ¬(qLo + u0).toNat < qLo.toNat := mt hiff.mpr h
            simp only [h, h2, decide_false, Bool.false_eq_true, ↓reduceIte])
  have seg4 : PtxSeg P numOut writeLocs s3 s4 (fun _ => False) :=
    PtxSeg.alu (by simp [s3, s2, s1, s0, hFlt]) (by simpa [s3, s2, s1, s0, hPc, RemPtxRegs.instrs] using hBody 4 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s3]; try rfl) rfl
      (by dsimp only [carry]; cases h : carryB <;> simp [AluOp.apply])
  have seg5 : PtxSeg P numOut writeLocs s4 s5 (fun _ => False) := by
    cases hsw : R.swapQHi1
    · exact PtxSeg.alu (by simp [s4, s3, s2, s1, s0, hFlt]) (by simpa [s4, s3, s2, s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 5 (by decide)) rfl
        (by simp [tstate_val_reg, s4, s3, s2, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 4) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 3) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 2) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 4) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 3) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 2) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 1) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 0) (by decide)), hU1]; try rfl)
        rfl (by simpa [qHi1] using alu_add_u64 qHi u1)
    · exact PtxSeg.alu (by simp [s4, s3, s2, s1, s0, hFlt]) (by simpa [s4, s3, s2, s1, s0, hPc, RemPtxRegs.instrs, hsw] using hBody 5 (by decide)) rfl
        (by simp [tstate_val_reg, s4, s3, s2, s1, s0,
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 4) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 3) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 1) (j := 2) (by decide) (by decide) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 4) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 3) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 2) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 1) (by decide)),
          tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 0) (by decide)), hU1]; try rfl)
        rfl (by rw [alu_add_u64, UInt64.add_comm])
  have seg6 : PtxSeg P numOut writeLocs s5 s6 (fun _ => False) :=
    PtxSeg.alu (by simp [s5, s4, s3, s2, s1, s0, hFlt]) (by simpa [s5, s4, s3, s2, s1, s0, hPc, RemPtxRegs.instrs] using hBody 6 (by decide)) rfl
      (by simp [tstate_val_reg, s5, s4,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 4) (j := 5) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by simpa [qEst] using alu_add_u64 qHi1 carry)
  have hD_s6 : s6.regs R.rD = some d.toNat := by
    simp [s6, s5, s4, s3, s2, s1, s0,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 6) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 5) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 4) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 3) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 2) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 1) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 0) (by decide)), hD]
  have hU0_s6 : s6.regs R.rU0 = some u0.toNat := by
    simp [s6, s5, s4, s3, s2, s1, s0,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 6) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 5) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 4) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 3) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 2) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 1) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 0) (by decide)), hU0]
  have hU1_s6 : s6.regs R.rU1 = some u1.toNat := by
    simp [s6, s5, s4, s3, s2, s1, s0,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 6) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 5) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 4) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 3) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 2) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 1) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 0) (by decide)), hU1]
  have hPc6 : s6.pc = pc0 + 7 := by simp [s6, s5, s4, s3, s2, s1, s0, hPc]
  have hFlt6 : s6.fault = false := by simp [s6, s5, s4, s3, s2, s1, s0, hFlt]
  have seg7 : PtxSeg P numOut writeLocs s6 s7 (fun _ => False) :=
    PtxSeg.alu hFlt6 (by simpa [hPc6, RemPtxRegs.instrs] using hBody 7 (by decide)) rfl
      (by simp [tstate_val_reg, s6, hD_s6]; try rfl) rfl (by simpa [pLo] using alu_mulLo_u64 qEst d)
  have seg8 : PtxSeg P numOut writeLocs s7 s8 (fun _ => False) :=
    PtxSeg.alu (by simp [s7, hFlt6]) (by simpa [s7, hPc6, RemPtxRegs.instrs] using hBody 8 (by decide)) rfl
      (by simp [tstate_val_reg, s7, s6,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 6) (j := 7) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 7) (by decide)), hD_s6]; try rfl)
      rfl (by rw [hMulHiToNat]; exact alu_mulHi_u64 qEst d)
  have seg9 : PtxSeg P numOut writeLocs s8 s9 (fun _ => False) :=
    PtxSeg.alu (by simp [s8, s7, hFlt6]) (by simpa [s8, s7, hPc6, RemPtxRegs.instrs] using hBody 9 (by decide)) rfl
      (by simp [tstate_val_reg, s8, s7,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 8) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 7) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 7) (j := 8) (by decide) (by decide) (by decide)), hU0_s6]; try rfl)
      rfl (by simpa [b0B] using alu_setp_lt_u64 u0 pLo)
  have seg10 : PtxSeg P numOut writeLocs s9 s10 (fun _ => False) :=
    PtxSeg.alu (by simp [s9, s8, s7, hFlt6]) (by simpa [s9, s8, s7, hPc6, RemPtxRegs.instrs] using hBody 10 (by decide)) rfl
      (by simp [tstate_val_reg, s9, s8, s7,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 9) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 8) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU0Not (i := 7) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 7) (j := 9) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 7) (j := 8) (by decide) (by decide) (by decide)), hU0_s6]; try rfl)
      rfl (by simpa [rLo0] using alu_sub_u64 u0 pLo)
  have seg11 : PtxSeg P numOut writeLocs s10 s11 (fun _ => False) :=
    PtxSeg.alu (by simp [s10, s9, s8, s7, hFlt6]) (by simpa [s10, s9, s8, s7, hPc6, RemPtxRegs.instrs] using hBody 11 (by decide)) rfl
      (by simp [tstate_val_reg, s10, s9, s8, s7,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 10) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 9) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 8) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hU1Not (i := 7) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 8) (j := 10) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 8) (j := 9) (by decide) (by decide) (by decide)), hU1_s6]; try rfl)
      rfl (by simpa [tHi0] using alu_sub_u64 u1 pHi)
  have seg12 : PtxSeg P numOut writeLocs s11 s12 (fun _ => False) :=
    PtxSeg.alu (by simp [s11, s10, s9, s8, s7, hFlt6]) (by simpa [s11, s10, s9, s8, s7, hPc6, RemPtxRegs.instrs] using hBody 12 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s11, s10, s9,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 9) (j := 11) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 9) (j := 10) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by dsimp only [tM1]; cases h : b0B <;> simp [AluOp.apply])
  have seg13 : PtxSeg P numOut writeLocs s12 s13 (fun _ => False) :=
    PtxSeg.alu (by simp [s12, s11, s10, s9, s8, s7, hFlt6]) (by simpa [s12, s11, s10, s9, s8, s7, hPc6, RemPtxRegs.instrs] using hBody 13 (by decide)) rfl
      (by simp [tstate_val_reg, s12, s11,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 11) (j := 12) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by simpa [rHi0] using alu_add_u64 tHi0 tM1)
  have hPc13 : s13.pc = pc0 + 14 := by simp [s13, s12, s11, s10, s9, s8, s7, hPc6]
  have hFlt13 : s13.fault = false := by simp [s13, s12, s11, s10, s9, s8, s7, hFlt6]
  have hD_s13 : s13.regs R.rD = some d.toNat := by
    simp [s13, s12, s11, s10, s9, s8, s7,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 13) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 12) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 11) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 10) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 9) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 8) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 7) (by decide)), hD_s6]
  have hRLo0_s13 : s13.regs R.t10 = some rLo0.toNat := by
    simp [s13, s12, s11, s10,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 13) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 12) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 11) (by decide) (by decide) (by decide))]
  have seg14 : PtxSeg P numOut writeLocs s13 s14 (fun _ => False) :=
    PtxSeg.alu hFlt13 (by simpa [hPc13, RemPtxRegs.instrs] using hBody 14 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s13]; try rfl) rfl
      (by simpa [pHiNe0] using alu_setp_ne_u64 rHi0 0)
  have seg15 : PtxSeg P numOut writeLocs s14 s15 (fun _ => False) :=
    PtxSeg.alu (by simp [s14, hFlt13]) (by simpa [s14, hPc13, RemPtxRegs.instrs] using hBody 15 (by decide)) rfl
      (by simp [tstate_val_reg, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 14) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 14) (by decide)), hRLo0_s13, hD_s13]; try rfl)
      rfl (by simpa [pGe0] using alu_setp_ge_u64 rLo0 d)
  have seg16 : PtxSeg P numOut writeLocs s15 s16 (fun _ => False) :=
    PtxSeg.alu (by simp [s15, s14, hFlt13]) (by simpa [s15, s14, hPc13, RemPtxRegs.instrs] using hBody 16 (by decide)) rfl
      (by simp [tstate_val_reg, s15, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 14) (j := 15) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by have h := alu_or_pred (pGe0 = true) (pHiNe0 = true); simpa [ge1] using h)
  have seg17 : PtxSeg P numOut writeLocs s16 s17 (fun _ => False) :=
    PtxSeg.alu (by simp [s16, s15, s14, hFlt13]) (by simpa [s16, s15, s14, hPc13, RemPtxRegs.instrs] using hBody 17 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s16, s15, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 16) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 15) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 14) (by decide)), hD_s13]; try rfl)
      rfl (by dsimp only [sub1]; cases h : ge1 <;> simp [AluOp.apply])
  have seg18 : PtxSeg P numOut writeLocs s17 s18 (fun _ => False) :=
    PtxSeg.alu (by simp [s17, s16, s15, s14, hFlt13]) (by simpa [s17, s16, s15, s14, hPc13, RemPtxRegs.instrs] using hBody 18 (by decide)) rfl
      (by simp [tstate_val_reg, s17, s16, s15, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 17) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 16) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 15) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 14) (by decide) (by decide) (by decide)), hRLo0_s13]; try rfl)
      rfl (by simpa [b1B] using alu_setp_lt_u64 rLo0 sub1)
  have seg19 : PtxSeg P numOut writeLocs s18 s19 (fun _ => False) :=
    PtxSeg.alu (by simp [s18, s17, s16, s15, s14, hFlt13]) (by simpa [s18, s17, s16, s15, s14, hPc13, RemPtxRegs.instrs] using hBody 19 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s18]; try rfl)
      rfl (by dsimp only [b1]; cases h : b1B <;> simp [AluOp.apply])
  have seg20 : PtxSeg P numOut writeLocs s19 s20 (fun _ => False) :=
    PtxSeg.alu (by simp [s19, s18, s17, s16, s15, s14, hFlt13]) (by simpa [s19, s18, s17, s16, s15, s14, hPc13, RemPtxRegs.instrs] using hBody 20 (by decide)) rfl
      (by simp [tstate_val_reg, s19, s18, s17, s16, s15, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 19) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 18) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 17) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 16) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 15) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 10) (j := 14) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 17) (j := 19) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 17) (j := 18) (by decide) (by decide) (by decide)), hRLo0_s13]; try rfl)
      rfl (by simpa [rLo1] using alu_sub_u64 rLo0 sub1)
  have hPc20 : s20.pc = pc0 + 21 := by simp [s20, s19, s18, s17, s16, s15, s14, hPc13]
  have hFlt20 : s20.fault = false := by simp [s20, s19, s18, s17, s16, s15, s14, hFlt13]
  have hD_s20 : s20.regs R.rD = some d.toNat := by
    simp [s20, s19, s18, s17, s16, s15, s14,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 20) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 19) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 18) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 17) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 16) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 15) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 14) (by decide)), hD_s13]
  have hRHi0_s20 : s20.regs R.t13 = some rHi0.toNat := by
    simp [s20, s19, s18, s17, s16, s15, s14, s13,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 20) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 19) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 18) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 17) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 16) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 15) (by decide) (by decide) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 13) (j := 14) (by decide) (by decide) (by decide))]
  have hB1_s20 : s20.regs R.t19 = some b1.toNat := by
    simp [s20, s19, tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 19) (j := 20) (by decide) (by decide) (by decide))]
  have seg21 : PtxSeg P numOut writeLocs s20 s21 (fun _ => False) :=
    PtxSeg.alu hFlt20 (by simpa [hPc20, RemPtxRegs.instrs] using hBody 21 (by decide)) rfl
      (by simp [tstate_val_reg, hRHi0_s20, hB1_s20]; try rfl) rfl
      (by simpa [pHiNe1] using alu_setp_ne_u64 rHi0 b1)
  have seg22 : PtxSeg P numOut writeLocs s21 s22 (fun _ => False) :=
    PtxSeg.alu (by simp [s21, hFlt20]) (by simpa [s21, hPc20, RemPtxRegs.instrs] using hBody 22 (by decide)) rfl
      (by simp [tstate_val_reg, s21, s20,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 20) (j := 21) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 21) (by decide)), hD_s20]; try rfl)
      rfl (by simpa [pGe1] using alu_setp_ge_u64 rLo1 d)
  have seg23 : PtxSeg P numOut writeLocs s22 s23 (fun _ => False) :=
    PtxSeg.alu (by simp [s22, s21, hFlt20]) (by simpa [s22, s21, hPc20, RemPtxRegs.instrs] using hBody 23 (by decide)) rfl
      (by simp [tstate_val_reg, s22, s21,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 21) (j := 22) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by have h := alu_or_pred (pGe1 = true) (pHiNe1 = true); simpa [ge2] using h)
  have seg24 : PtxSeg P numOut writeLocs s23 s24 (fun _ => False) :=
    PtxSeg.alu (by simp [s23, s22, s21, hFlt20]) (by simpa [s23, s22, s21, hPc20, RemPtxRegs.instrs] using hBody 24 (by decide)) rfl
      (by simp [tstate_val_reg, tstate_val_imm, s23, s22, s21,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 23) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 22) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hDNot (i := 21) (by decide)), hD_s20]; try rfl)
      rfl (by dsimp only [sub2]; cases h : ge2 <;> simp [AluOp.apply])
  have seg25 : PtxSeg P numOut writeLocs s24 s25 (fun _ => False) :=
    PtxSeg.alu (by simp [s24, s23, s22, s21, hFlt20]) (by simpa [s24, s23, s22, s21, hPc20, RemPtxRegs.instrs] using hBody 25 (by decide)) rfl
      (by simp [tstate_val_reg, s24, s23, s22, s21, s20,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 20) (j := 24) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 20) (j := 23) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 20) (j := 22) (by decide) (by decide) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNeOf (i := 20) (j := 21) (by decide) (by decide) (by decide))]; try rfl)
      rfl (by simpa [rLo2] using alu_sub_u64 rLo1 sub2)
  have hS_s25 : s25.regs R.rS = some (s &&& 63).toNat := by
    have hS6 : s6.regs R.rS = some (s &&& 63).toNat := by
      simp [s6, s5, s4, s3, s2, s1, s0,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 6) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 5) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 4) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 3) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 2) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 1) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 0) (by decide)), hS]
    have hS13 : s13.regs R.rS = some (s &&& 63).toNat := by
      simp [s13, s12, s11, s10, s9, s8, s7,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 13) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 12) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 11) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 10) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 9) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 8) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 7) (by decide)), hS6]
    have hS20 : s20.regs R.rS = some (s &&& 63).toNat := by
      simp [s20, s19, s18, s17, s16, s15, s14,
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 20) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 19) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 18) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 17) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 16) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 15) (by decide)),
        tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 14) (by decide)), hS13]
    simp [s25, s24, s23, s22, s21,
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 25) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 24) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 23) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 22) (by decide)),
      tstate_set_regs_ne _ (by simpa [RemPtxRegs.written] using hNotMem hSNot (i := 21) (by decide)), hS20]
  have seg26 : PtxSeg P numOut writeLocs s25 s26 (fun _ => False) :=
    PtxSeg.alu (by simp [s25, s24, s23, s22, s21, hFlt20])
      (by simpa [s25, s24, s23, s22, s21, hPc20, RemPtxRegs.instrs] using hBody 26 (by decide)) rfl
      (by simp [tstate_val_reg, s25, hS_s25]; try rfl) rfl
      (by simpa [out] using alu_shr_u64 rLo2 s)
  let thenNW {a b c : TState Reg}
      (x : PtxSeg P numOut writeLocs a b (fun _ => False))
      (y : PtxSeg P numOut writeLocs b c (fun _ => False)) :
      PtxSeg P numOut writeLocs a c (fun _ => False) :=
    (x.trans y (fun _ h => h.elim)).weakenWritten (fun _ h => h.elim id id)
  exact thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW
    (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW (thenNW
      seg0 seg1) seg2) seg3) seg4) seg5) seg6) seg7) seg8) seg9) seg10) seg11) seg12) seg13)
    seg14) seg15) seg16) seg17) seg18) seg19) seg20) seg21) seg22) seg23) seg24) seg25) seg26

end PtxSym
