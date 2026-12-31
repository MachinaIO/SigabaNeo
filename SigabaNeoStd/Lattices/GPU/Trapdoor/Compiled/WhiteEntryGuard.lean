import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryBoot

/-!
# The warp guard and the loop setup of `white_kernel`

A warp from 1336 on takes the branch at instruction 12 to the final `ret`
without touching memory. Any other lane falls through instructions 13 to 24
and arrives at instruction 25 with round zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem}

theorem baseWord {t : Id p} (a : Active t) :
    low32 (u (warp t) * UInt64.ofNat 840) = u (warp t*840) := by
  rw [← UInt64.ofNat_mul,low32_ofNat (by unfold Active at a; omega)]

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

/-- Instructions 12 to 24 on a lane that passes the guard. -/
theorem setup {t : Id p} {s : Thread} (a : Active t) (hs : Abs s 12 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 25 (entered t) := by
  have hl := lane_lt t
  have flag : guarded t = (14,0)::frame t := by rw [guarded,ite_eq_left a]
  rw [flag] at hs
  have hb := baseWord a
  obtain ⟨b,gate,hb'⟩ := fall (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) hs (code t) (dest := 2256) (p := 14) rfl rfl
  obtain ⟨c,first,hc⟩ := straight (R := R) (M := (machine p).init) (N := N) hb' (code t)
    (window t) 4 []
    ((18,shl32 (UInt64.ofNat 4294967295) (u (lane t)))::(16,u (warp t*840))::frame t) rfl
    ⟨rfl,congrArg some (by rw [hb,low32_ofNat (by unfold Active at a; omega)]),
      rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨d,flip,hd⟩ := aluStep (R := R) (M := (machine p).init) (N := N) hc (code t)
    (o := .not 32) (dst := 19) (args := [.reg 18]) rfl rfl
    [(shl32 (UInt64.ofNat 4294967295) (u (lane t))).toNat]
    (by simp [TState.val,hc.2.2 18 _ rfl]) rfl (u (2^lane t-1)) (maskWord t)
  have sum : u (warp t*840) + low32 (u (lane t)) = u (warp t*840+lane t) := by
    rw [low32_ofNat (by omega),← UInt64.ofNat_add]
  have reserve : u (warp t*840) + UInt64.ofNat 768 = u (warp t*840+768) := by
    rw [← UInt64.ofNat_add]
  obtain ⟨z,last,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hd (code t)
    (window t) 7 [] (entered t) rfl
    ⟨rfl,congrArg some sum,congrArg some reserve,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨z,gate.before (first.before (flip.before last)),hz⟩

/-- Instruction 12 on a warp beyond the tape. -/
theorem leave {t : Id p} {s : Thread} (a : ¬Active t) (hs : Abs s 12 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 2256 (frame t) := by
  have flag : guarded t = (14,1)::frame t := by rw [guarded,ite_eq_right a]
  rw [flag] at hs
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) (v := 1) hs (code t) (dest := 2256) (p := 14) rfl rfl (by decide)
  exact ⟨z,jump,hz.sub (Live.sub (ρ := (14,1)::frame t) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

/-- Instructions 0 to 24: an entered lane reaches the first round. -/
theorem enter (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 25 (entered t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := setup (R := R) (N := N) a hb
  exact ⟨z,first.before rest,hz⟩

/-- Instructions 0 to 12: a lane beyond the tape reaches the final `ret`. -/
theorem skip (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 2256 (frame t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := leave (R := R) (N := N) a hb
  exact ⟨z,first.before rest,hz⟩

/-- A lane beyond the tape completes with an empty write set. -/
theorem retire (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t)
    {W : Id p → WriteSet} (hW : W t = blank) : Done (machine p) t R W N := by
  obtain ⟨z,lane,hz⟩ := skip (R := R) (N := N) h ro a
  rw [← hW] at lane
  exact done lane hz (code t) exit_code (fun _ hr => .inl hr)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
