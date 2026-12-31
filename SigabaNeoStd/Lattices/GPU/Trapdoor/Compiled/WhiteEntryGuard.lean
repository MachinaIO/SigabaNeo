import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryBoot

/-!
# The warp guard and the loop setup of `white_kernel`

A warp from `(136+w)*8` on takes the branch at instruction 12 to the final
`ret` without touching memory. Any other lane falls through instructions 13 to 24
and arrives at instruction 25 with round zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem}

theorem active_lt (h : Bounded p) {t : Id p} (a : Active t) : warp t < 1568 := by
  have := h.width
  unfold Active Params.warps at a
  omega

theorem baseWord (h : Bounded p) {t : Id p} (a : Active t) {len : ℕ} (hl : len ≤ 1608) :
    low32 (u (warp t) * UInt64.ofNat len) = u (warp t*len) := by
  have := Nat.mul_le_mul (active_lt h a).le hl
  rw [← UInt64.ofNat_mul,low32_ofNat (by omega)]

theorem maskWord (t : Id p) :
    (AluOp.not 32).apply [(shl32 (UInt64.ofNat 4294967295) (u (lane t))).toNat] =
      (u (2^lane t-1)).toNat := by
  have hl := lane_lt t
  have hp : 2^lane t ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have m : (lane t).min 32 = lane t := Nat.min_eq_left (by omega)
  rw [shl32,toNat_ofNat_lt (by omega : lane t < 2^64),Nat.mod_eq_of_lt (by omega : lane t < 2^32),
    m,toNat_ofNat_lt (by omega : 2^lane t-1 < 2^64)]
  change 2^32-1-UInt64.toNat (UInt64.ofNat (4294967295 <<< lane t % 2^32)) % 2^32 = _
  rw [toNat_ofNat_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),Nat.mod_mod]
  exact mask_eq _ hl

/-- Registers of an entered lane for a row of `len` words whose tie triples
start at word `first`. -/
def enteredAt (t : Id p) (len first : ℕ) : SymRegs :=
  (19,u (2^lane t-1))::(21,u (warp t*len+lane t))::(22,u (warp t*len+first))::
    (23,0)::(24,0)::(25,0)::(26,0)::frame t

set_option hygiene false in
/-- Instructions 13 to 24 for one of the two row lengths. -/
local macro "setup_row" len:num first:num : tactic => `(tactic| (
  have hb := baseWord h a (len := $len) (by decide)
  have wide := Nat.mul_le_mul (active_lt h a).le (show $len ≤ 1608 by decide)
  obtain ⟨c,first,hc⟩ := straight (R := R) (M := (machine p).init) (N := N) hb' code
    (window t) 4 []
    ((18,shl32 (UInt64.ofNat 4294967295) (u (lane t)))::(16,u (warp t*$len))::frame t) rfl
    ⟨rfl,congrArg some (by rw [hb,low32_ofNat (by omega)]),
      rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨d,flip,hd⟩ := aluStep (R := R) (M := (machine p).init) (N := N) hc code
    (o := .not 32) (dst := 19) (args := [.reg 18]) rfl rfl
    [(shl32 (UInt64.ofNat 4294967295) (u (lane t))).toNat]
    (by simp [TState.val,hc.2.2 18 _ rfl]) rfl (u (2^lane t-1)) (maskWord t)
  have sum : u (warp t*$len) + low32 (u (lane t)) = u (warp t*$len+lane t) := by
    rw [low32_ofNat (by omega),← UInt64.ofNat_add]
  have reserve : u (warp t*$len) + UInt64.ofNat $first = u (warp t*$len+$first) := by
    rw [← UInt64.ofNat_add]
  obtain ⟨z,last,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hd code
    (window t) 7 [] (enteredAt t $len $first) rfl
    ⟨rfl,congrArg some sum,congrArg some reserve,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨z,gate.before (first.before (flip.before last)),hz⟩))

/-- Instructions 12 to 24 on a lane that passes the guard. -/
theorem setup (h : Bounded p) {t : Id p} {s : Thread} (a : Active t)
    (hs : Abs s 12 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 25 (entered t) := by
  have hl := lane_lt t
  have flag : guarded t = (14,0)::frame t := by rw [guarded,ite_eq_left a]
  rw [flag] at hs
  have code := listed h.plain t
  obtain ⟨b,gate,hb'⟩ := fall (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) hs code (dest := 2256) (p := 14) rfl rfl
  have shape : entered t = enteredAt t (row p.shift) (reserve p.shift) := rfl
  rw [shape]
  unfold listing at code
  rcases shape_cases p.shift with ⟨-,-,e₂,e₃,-⟩ | ⟨-,-,e₂,e₃,-⟩ <;> rw [e₂,e₃] at code ⊢
  · setup_row 840 768
  · setup_row 1608 1536

/-- Instruction 12 on a warp beyond the tape. -/
theorem leave (h : Bounded p) {t : Id p} {s : Thread} (a : ¬Active t)
    (hs : Abs s 12 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 2256 (frame t) := by
  have flag : guarded t = (14,1)::frame t := by rw [guarded,ite_eq_right a]
  rw [flag] at hs
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) (v := 1) hs (listed h.plain t) (dest := 2256) (p := 14) rfl rfl (by decide)
  exact ⟨z,jump,hz.sub (Live.sub (ρ := (14,1)::frame t) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

/-- Instructions 0 to 24: an entered lane reaches the first round. -/
theorem enter (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 25 (entered t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := setup (R := R) (N := N) h a hb
  exact ⟨z,first.before rest,hz⟩

/-- Instructions 0 to 12: a lane beyond the tape reaches the final `ret`. -/
theorem skip (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 2256 (frame t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := leave (R := R) (N := N) h a hb
  exact ⟨z,first.before rest,hz⟩

/-- A lane beyond the tape completes with an empty write set. -/
theorem retire (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t)
    {W : Id p → WriteSet} (hW : W t = blank) : Done (machine p) t R W N := by
  obtain ⟨z,lane,hz⟩ := skip (R := R) (N := N) h ro a
  rw [← hW] at lane
  exact done lane hz (listed h.plain t) (exit_code _ _) (fun _ hr => .inl hr)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
