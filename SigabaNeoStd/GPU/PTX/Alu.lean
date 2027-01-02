import SigabaNeoStd.GPU.PTX.Exec
import SigabaNeoStd.GPU.PTX.ArithmeticLimb

/-!
# Reusable Lachesis PTX ALU & Step Combinators (`PtxSym.Alu`)

Provides:
1. Exact `AluOp.apply` ↔ `UInt64` arithmetic bridge lemmas;
2. `TState` register-lookup / update simp lemmas;
3. One-line `PtxSeg` builders (`alu`, `braTaken`, `braFall`, `exit`, `ldParam64`, `ldHeap`,
   `ldHeap8`, `stHeap64`, `stHeap32`) so every PTX kernel proof stays compact and fast.
-/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. `TState` register-lookup and state-update lemmas -/

@[simp] theorem tstate_set_regs_eq (s : TState Reg) (d : Reg) (v : ℕ) :
    (s.set d v).regs d = some v := by
  simp [TState.set]

@[simp] theorem tstate_set_regs_ne (s : TState Reg) {d r : Reg} (h : r ≠ d) (v : ℕ) :
    (s.set d v).regs r = s.regs r := by
  simp [TState.set, h]

@[simp] theorem tstate_set_pc (s : TState Reg) (d : Reg) (v : ℕ) :
    (s.set d v).pc = s.pc := rfl

@[simp] theorem tstate_set_fault (s : TState Reg) (d : Reg) (v : ℕ) :
    (s.set d v).fault = s.fault := rfl

@[simp] theorem tstate_adv_regs (s : TState Reg) (r : Reg) :
    s.adv.regs r = s.regs r := rfl

@[simp] theorem tstate_adv_pc (s : TState Reg) :
    s.adv.pc = s.pc + 1 := rfl

@[simp] theorem tstate_adv_fault (s : TState Reg) :
    s.adv.fault = s.fault := rfl

@[simp] theorem tstate_val_reg (env : Env Reg Loc) (s : TState Reg) (r : Reg) :
    s.val env (.reg r) = s.regs r := rfl

@[simp] theorem tstate_val_imm (env : Env Reg Loc) (s : TState Reg) (n : ℕ) :
    s.val env (.imm n) = some n := rfl

@[simp] theorem tstate_val_disp (env : Env Reg Loc) (s : TState Reg) (r : Reg) (w : ℕ) (k : ℤ) :
    s.val env (.disp r w k) = (s.regs r).map fun v => ofInt w ((v : ℤ) + k) := rfl

theorem ofInt_add_nat_u64 (a b : ℕ) (h : a + b < 2 ^ 64) :
    ofInt 64 ((a : ℤ) + (b : ℤ)) = a + b := by
  unfold ofInt
  have hcast : ((a : ℤ) + (b : ℤ)) = ((a + b : ℕ) : ℤ) := by omega
  rw [hcast]
  have hmod : (((a + b : ℕ) : ℤ) % (2 ^ 64 : ℤ)) = ((a + b : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)
  rw [hmod]; rfl

theorem ofInt_sub_u64 (a b : UInt64) :
    ofInt 64 ((a.toNat : ℤ) - (b.toNat : ℤ)) = (a - b).toNat := by
  unfold ofInt
  rw [UInt64.toNat_sub]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  by_cases hle : b.toNat ≤ a.toNat
  · have h1 : (a.toNat : ℤ) - (b.toNat : ℤ) = ((a.toNat - b.toNat : ℕ) : ℤ) := by omega
    have h2 : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
      have : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, Int.emod_eq_of_lt (by positivity) (by omega)]; rfl
  · have h1 : (a.toNat : ℤ) - (b.toNat : ℤ) = ((2 ^ 64 - b.toNat + a.toNat : ℕ) : ℤ) - (2 ^ 64 : ℤ) := by omega
    have h2 : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - b.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, Int.sub_emod_right, Int.emod_eq_of_lt (by positivity) (by omega)]; rfl

/-! ## 2. `AluOp.apply` ↔ `UInt64` bridge lemmas -/

@[simp] theorem alu_mov (x : ℕ) : AluOp.apply .mov [x] = x := rfl

theorem alu_add_u64 (a b : UInt64) :
    AluOp.apply (.add 64) [a.toNat, b.toNat] = (a + b).toNat := by
  simp [AluOp.apply, UInt64.toNat_add]

theorem alu_add_nat_lt {a b : ℕ} (h : a + b < 2 ^ 64) :
    AluOp.apply (.add 64) [a, b] = a + b := by
  change (a + b) % 2 ^ 64 = a + b
  exact Nat.mod_eq_of_lt h

theorem alu_sub_u64 (a b : UInt64) :
    AluOp.apply (.sub 64) [a.toNat, b.toNat] = (a - b).toNat :=
  ofInt_sub_u64 a b

theorem alu_mulLo_u64 (a b : UInt64) :
    AluOp.apply (.mulLo 64) [a.toNat, b.toNat] = (a * b).toNat := by
  simp [AluOp.apply, UInt64.toNat_mul]

theorem alu_mulHi_u64 (a b : UInt64) :
    AluOp.apply (.mulHi 64 false) [a.toNat, b.toNat] = a.toNat * b.toNat / 2 ^ 64 := by
  unfold AluOp.apply product ofInt
  have ha : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt a.toNat_lt
  have hb : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt b.toNat_lt
  have hlt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by have := a.toNat_lt; have := b.toNat_lt; nlinarith)
  simp only [Bool.false_eq_true, ↓reduceIte, ha, hb]
  have hdiv : ((a.toNat * b.toNat : ℕ) : ℤ) / (2 ^ 64 : ℤ) = ((a.toNat * b.toNat / 2 ^ 64 : ℕ) : ℤ) := by
    rfl
  rw [hdiv, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]; rfl

theorem alu_and_u64 (a b : UInt64) :
    AluOp.apply (.and 64) [a.toNat, b.toNat] = (a &&& b).toNat := by
  change (a.toNat &&& b.toNat) % 2 ^ 64 = (a &&& b).toNat
  rw [← UInt64.toNat_and, Nat.mod_eq_of_lt (a &&& b).toNat_lt]

theorem alu_or_pred (p q : Prop) [Decidable p] [Decidable q] :
    AluOp.apply (.or 1) [if p then 1 else 0, if q then 1 else 0] = if (p ∨ q) then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [AluOp.apply, hp, hq]

theorem alu_shl_one_u64 (a : UInt64) :
    AluOp.apply (.shl 64) [a.toNat, 1] = (a + a).toNat := by
  change (a.toNat <<< Nat.min (1 % 2 ^ 32) 64) % 2 ^ 64 = (a + a).toNat
  have hmin : Nat.min (1 % 2 ^ 32) 64 = 1 := by decide
  rw [hmin, Nat.shiftLeft_eq, pow_one, UInt64.toNat_add]
  congr 1; omega

theorem alu_shr_u64 (a s : UInt64) :
    AluOp.apply (.shr 64 false) [a.toNat, (s &&& 63).toNat] = (a >>> (s &&& 63)).toNat := by
  change (a.toNat % 2 ^ 64) >>> Nat.min ((s &&& 63).toNat % 2 ^ 32) 64 = (a >>> (s &&& 63)).toNat
  have hsLt : (s &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmin : Nat.min ((s &&& 63).toNat % 2 ^ 32) 64 = (s &&& 63).toNat := by
    rw [Nat.mod_eq_of_lt (by omega : (s &&& 63).toNat < 2 ^ 32)]
    exact Nat.min_eq_left (by omega)
  rw [Nat.mod_eq_of_lt a.toNat_lt, hmin, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hsLt]

theorem alu_cvt_u32_u64_lt {x : ℕ} (hx : x < 2 ^ 32) :
    AluOp.apply (.cvt 32 64 false) [x] = x := by
  change (x % 2 ^ 64) % 2 ^ 32 = x
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt hx]

theorem alu_setp_lt_u64 (a b : UInt64) :
    AluOp.apply (.setp .lt 64 false) [a.toNat, b.toNat] = if a.toNat < b.toNat then 1 else 0 := by
  simp [AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]

theorem alu_setp_ge_u64 (a b : UInt64) :
    AluOp.apply (.setp .ge 64 false) [a.toNat, b.toNat] = if b.toNat ≤ a.toNat then 1 else 0 := by
  simp [AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]

theorem alu_setp_eq_u64 (a b : UInt64) :
    AluOp.apply (.setp .eq 64 true) [a.toNat, b.toNat] = if a.toNat = b.toNat then 1 else 0 := by
  unfold AluOp.apply Cmp.on Cmp.test toInt
  simp only [↓reduceIte, Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt, beq_iff_eq]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  split_ifs <;> first | rfl | omega

theorem alu_setp_ne_u64 (a b : UInt64) :
    AluOp.apply (.setp .ne 64 true) [a.toNat, b.toNat] = if a.toNat ≠ b.toNat then 1 else 0 := by
  unfold AluOp.apply Cmp.on Cmp.test toInt
  simp only [↓reduceIte, Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt, bne_iff_ne]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  split_ifs <;> first | rfl | omega

theorem alu_setp_eq_s16_byte (b : UInt8) :
    AluOp.apply (.setp .eq 16 true) [b.toNat, 0] = if b.toNat = 0 then 1 else 0 := by
  unfold AluOp.apply Cmp.on Cmp.test toInt
  have hb : b.toNat < 256 := b.toNat_lt
  simp only [↓reduceIte, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 16),
    Nat.zero_mod, beq_iff_eq]
  split_ifs <;> first | rfl | omega

theorem alu_selp_prop (x y : ℕ) (p : Prop) [Decidable p] :
    AluOp.apply .selp [x, y, if p then 1 else 0] = if p then x else y := by
  by_cases hp : p <;> simp [AluOp.apply, hp]

theorem guard_eval_pred (env : Env Reg Loc) (s : TState Reg) (r : Reg) (p : Prop) [Decidable p]
    (hReg : s.regs r = some (if p then 1 else 0)) :
    Guard.eval env s (some (r, true)) = some (decide p) := by
  unfold Guard.eval
  by_cases hp : p <;> simp [hReg, hp, TState.val]

/-! ## 3. One-line `PtxSeg` builders -/

section SegHelpers

variable {T : Type} [Subsingleton T] [Inhabited T]
  {P : Prog T Nat Nat Loc Reg} {numOut : ℕ} {writeLocs : Loc → Prop}

/-- Single ALU instruction step with explicit computed value `v = o.apply vals`. -/
def PtxSeg.alu {s : TState Reg} {o : AluOp} {dst : Reg} {srcs : List (Src Reg)}
    {vals : List ℕ} {v : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .alu o dst srcs))
    (hArity : srcs.length = o.arity)
    (hVals : srcs.mapM (s.val (P.env default)) = some vals)
    (hUnspec : o.unspec vals = none)
    (hRes : o.apply vals = v) :
    PtxSeg P numOut writeLocs s (s.set dst v).adv (fun _ => False) :=
  let h := ptx_step_alu hFault hCode hArity hVals hUnspec
  PtxSeg.singlePure (hRes ▸ h.1) (fun r s' hv => hRes ▸ h.2 r s' hv)

/-- Single taken branch step. -/
def PtxSeg.braTaken {s : TState Reg} {g : Guard Reg} {tgt : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (g, .bra tgt))
    (hGuard : g.eval (P.env default) s = some true) :
    PtxSeg P numOut writeLocs s { s with pc := tgt } (fun _ => False) :=
  let h := ptx_step_bra_taken hFault hCode hGuard
  PtxSeg.singlePure h.1 h.2

/-- Single fall-through branch step. -/
def PtxSeg.braFall {s : TState Reg} {g : Guard Reg} {tgt : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (g, .bra tgt))
    (hGuard : g.eval (P.env default) s = some false) :
    PtxSeg P numOut writeLocs s s.adv (fun _ => False) :=
  let h := ptx_step_bra_fall hFault hCode hGuard
  PtxSeg.singlePure h.1 h.2

/-- Single `.exit` step. -/
def PtxSeg.exit {s : TState Reg}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .exit)) :
    PtxSeg P numOut writeLocs s { s with pc := (P.env default).code.length } (fun _ => False) :=
  let h := ptx_step_exit hFault hCode
  PtxSeg.singleExit h.1 h.2

/-- Single 64-bit `.param` load (`ld.param.u64 dst, [addr]`). -/
def PtxSeg.ldParam64 {s : TState Reg} {dst : Reg} {addrSrc : Src Reg}
    {addr : ℕ} {vname : String} {val : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .ld .weak (.sp .param) 8 [dst] addrSrc))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hElems : (P.env default).elems (.sp .param) 8 1 addr =
      some [(List.range 8).map fun j => .byte vname none j])
    (hNoWr : ∀ j < 8, ¬ writeLocs (.byte vname none j))
    (hValLt : val < 2 ^ 64)
    (hInit : ∀ j < 8, P.init (.byte vname none j) = .num (bits val (8 * j) 8)) :
    PtxSeg P numOut writeLocs s (s.set dst val).adv (fun _ => False) :=
  let ls := (List.range 8).map fun j => Loc.byte vname none j
  let h := ptx_step_ld hFault hCode hAddr hElems hValLt
  PtxSeg.singleRead h.1 h.2
    (fun l hl => by
      rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
      exact ⟨.inr ⟨vname, j, rfl⟩, hNoWr j (List.mem_range.mp hj)⟩)
    (by simpa [ls] using hValLt)
    (fun j l hjl => by
      by_cases hj : j < 8
      · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjl
        subst hjl; exact hInit j hj
      · rw [List.getElem?_eq_none (by simp; omega)] at hjl; cases hjl)

/-- Single scalar `.global` heap load of `w` bytes from allocation `k` at offset `off`. -/
def PtxSeg.ldHeap (w : ℕ) {s : TState Reg} {dst : Reg} {addrSrc : Src Reg}
    {addr k off val : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .ld .weak (.sp .global) w [dst] addrSrc))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hElems : (P.env default).elems (.sp .global) w 1 addr =
      some [(List.range w).map fun j => .heap k (off + j)])
    (hNoWr : ∀ j < w, ¬ writeLocs (.heap k (off + j)))
    (hValLt : val < 2 ^ (8*w))
    (hInit : ∀ j < w, P.init (.heap k (off + j)) = .num (bits val (8 * j) 8)) :
    PtxSeg P numOut writeLocs s (s.set dst val).adv (fun _ => False) :=
  let ls := (List.range w).map fun j => Loc.heap k (off + j)
  let h := ptx_step_ld hFault hCode hAddr hElems hValLt
  PtxSeg.singleRead h.1 h.2
    (fun l hl => by
      rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
      exact ⟨.inl ⟨k, off + j, rfl⟩, hNoWr j (List.mem_range.mp hj)⟩)
    (by simpa [ls] using hValLt)
    (fun j l hjl => by
      by_cases hj : j < w
      · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjl
        subst hjl; exact hInit j hj
      · rw [List.getElem?_eq_none (by simp; omega)] at hjl; cases hjl)

/-- Single 8-bit `.global` heap load (`ld.global.u8 dst, [addr]`) from allocation `k` at offset `off`. -/
def PtxSeg.ldHeap8 {s : TState Reg} {dst : Reg} {addrSrc : Src Reg}
    {addr k off : ℕ} {b : UInt8}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .ld .weak (.sp .global) 1 [dst] addrSrc))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hElems : (P.env default).elems (.sp .global) 1 1 addr =
      some [(List.range 1).map fun j => .heap k (off + j)])
    (hNoWr : ¬ writeLocs (.heap k off))
    (hInit : P.init (.heap k off) = .num b.toNat) :
    PtxSeg P numOut writeLocs s (s.set dst b.toNat).adv (fun _ => False) :=
  PtxSeg.ldHeap 1 hFault hCode hAddr hElems
    (fun j hj => by obtain rfl : j = 0 := (by omega); exact hNoWr) b.toNat_lt
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Nat.add_zero, Nat.mul_zero, bits, pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt b.toNat_lt, hInit])

/-- Single 64-bit `.global` heap store (`st.global.u64 [addr], valSrc`) to allocation `k` at `off`. -/
def PtxSeg.stHeap64 {s : TState Reg} {addrSrc valSrc : Src Reg}
    {addr k off x : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .st .weak (.sp .global) 8 addrSrc [valSrc]))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hVal : s.val (P.env default) valSrc = some x)
    (hElems : (P.env default).elems (.sp .global) 8 1 addr =
      some [(List.range 8).map fun j => .heap k (off + j)])
    (hWr : isWritableAllocIdx numOut k = true)
    (hInWr : ∀ j < 8, writeLocs (.heap k (off + j))) :
    PtxSeg P numOut writeLocs s s.adv (fun l => ∃ j < 8, l = .heap k (off + j)) :=
  let h := ptx_step_st hFault hCode hAddr hVal hElems
  PtxSeg.singleWrite hWr hInWr h.1 h.2

theorem PtxSeg.stHeap64_hasWrite {s : TState Reg} {addrSrc valSrc : Src Reg}
    {addr k off x : ℕ} (hx : x < 2 ^ 64)
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .st .weak (.sp .global) 8 addrSrc [valSrc]))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hVal : s.val (P.env default) valSrc = some x)
    (hElems : (P.env default).elems (.sp .global) 8 1 addr =
      some [(List.range 8).map fun j => .heap k (off + j)])
    (hWr : isWritableAllocIdx numOut k = true)
    (hInWr : ∀ j < 8, writeLocs (.heap k (off + j)))
    (j : ℕ) (hj : j < 8) :
    HasWrite (PtxSeg.stHeap64 (P := P) (numOut := numOut) (writeLocs := writeLocs)
      hFault hCode hAddr hVal hElems hWr hInWr).tr k (off + j)
      (((UInt64.ofNat x >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) := by
  refine ⟨0, (List.range 8).map fun j => .heap k (off + j), x % 2 ^ 64, j, rfl, ?_, ?_⟩
  · simp [hj]
  · rw [Nat.mod_eq_of_lt hx]
    exact val_part_u64_byte x hx j hj

/-- Single 32-bit `.global` heap store (`st.global.u32 [addr], valSrc`) to status allocation `5`. -/
def PtxSeg.stHeap32 {s : TState Reg} {addrSrc valSrc : Src Reg}
    {addr x : ℕ}
    (hFault : s.fault = false)
    (hCode : (P.env default).code[s.pc]? = some (none, .st .weak (.sp .global) 4 addrSrc [valSrc]))
    (hAddr : s.val (P.env default) addrSrc = some addr)
    (hVal : s.val (P.env default) valSrc = some x)
    (hElems : (P.env default).elems (.sp .global) 4 1 addr =
      some [(List.range 4).map fun j => .heap 5 j])
    (hWr : isWritableAllocIdx numOut 5 = true)
    (hInWr : ∀ j < 4, writeLocs (.heap 5 j)) :
    PtxSeg P numOut writeLocs s s.adv (fun l => ∃ j < 4, l = .heap 5 j) :=
  let h := ptx_step_st hFault hCode hAddr hVal hElems
  (PtxSeg.singleWrite (off := 0) (width := 4) hWr (by simpa using hInWr)
    (by simpa using h.1) (by simpa using h.2)).weakenWritten (fun l ⟨j, hj, hl⟩ => ⟨j, hj, by simpa using hl⟩)

end SegHelpers

end PtxSym
