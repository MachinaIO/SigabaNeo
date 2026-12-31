import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryBoot

/-!
# The thread guard and the address setup of `gadget_kernel`

A thread from 8192 on takes the branch at instruction 11 to the final `exit`
without touching memory. Any other lane falls through instructions 12 to 21
and arrives at instruction 22 with its coefficient index, the address of its
target word and the address of its output row.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem}

/-- Number of 64-bit words of `out->x` before the gadget rows. -/
def rows := 139264

/-- Registers of an entered lane at the first load: the coefficient index
twice, the coin pointer, the address of the target word, the first gadget
row and the address of the output word of the coefficient. -/
def entered (t : Id p) : SymRegs :=
  (14,u (coeff t))::(16,u p.coins.addr)::(17,u (coeff t))::
    (19,addPtr p.target.addr (4*coeff t))::(21,u (rows+coeff t))::
    (23,addPtr p.out.addr (8*coeff t))::frame t

theorem coeff_small (h : Bounded p) (t : Id p) : coeff t < 2^27 := by
  have := thread_small h t
  unfold coeff
  omega

theorem coeffWord (h : Bounded p) (t : Id p) :
    shrw 32 (u (thread t)) (UInt64.ofNat 3) = u (coeff t) := by
  have := thread_small h t
  rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  change u (thread t >>> 3) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem strideWord (h : Bounded p) (t : Id p) {w : ℕ} (hw : w < 2^32) :
    wide (u (coeff t)) (UInt64.ofNat w) = u (w*coeff t) :=
  stride (by have := coeff_small h t; omega) hw

theorem rowWord (h : Bounded p) (t : Id p) :
    low32 (u (coeff t) + UInt64.ofNat 139264) = u (rows+coeff t) := by
  have := coeff_small h t
  rw [← UInt64.ofNat_add,low32_ofNat (by omega),Nat.add_comm]
  rfl

/-- Instructions 11 to 21 on a lane that passes the guard. -/
theorem setup (h : Bounded p) {t : Id p} {s : Thread} (a : Active t)
    (hs : Abs s 11 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 22 (entered t) := by
  have hc := coeff_small h t
  have flag : guarded t = (13,0)::frame t := by rw [guarded,ite_eq_left a]
  rw [flag] at hs
  have c32 : low32 (u (coeff t)) = u (coeff t) := low32_ofNat (by omega)
  exact straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 11 []
    (entered t) rfl
    ⟨rfl,congrArg some (coeffWord h t),rfl,
      congrArg some (by rw [coeffWord h t,c32]),
      congrArg some (by rw [coeffWord h t,strideWord h t (by decide)]; rfl),
      congrArg some (by rw [coeffWord h t,rowWord h t,low32_ofNat (by unfold rows; omega)]),
      congrArg some (by rw [coeffWord h t,strideWord h t (by decide)]; rfl),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Instruction 11 on a thread beyond the last coefficient. -/
theorem leave {t : Id p} {s : Thread} (a : ¬Active t) (hs : Abs s 11 (guarded t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5175 (frame t) := by
  have flag : guarded t = (13,1)::frame t := by rw [guarded,ite_eq_right a]
  rw [flag] at hs
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) (v := 1) hs (code t) (dest := 5175) (p := 13) rfl rfl (by decide)
  exact ⟨z,jump,hz.sub (Live.sub (ρ := (13,1)::frame t)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

/-- Instructions 0 to 21: an entered lane reaches its first load. -/
theorem enter (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 22 (entered t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := setup (R := R) (N := N) h a hb
  exact ⟨z,first.before rest,hz⟩

/-- Instructions 0 to 11: a thread beyond the last coefficient reaches the
final `exit`. -/
theorem skip (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 5175 (frame t) := by
  obtain ⟨b,first,hb⟩ := boot (R := R) (N := N) h ro t
  obtain ⟨z,rest,hz⟩ := leave (R := R) (N := N) a hb
  exact ⟨z,first.before rest,hz⟩

/-- A thread beyond the last coefficient completes with an empty write set. -/
theorem retire (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) {t : Id p} (a : ¬Active t)
    {W : Id p → WriteSet} (hW : W t = blank) : Done (machine p) t R W N := by
  obtain ⟨z,lane,hz⟩ := skip (R := R) (N := N) h ro a
  rw [← hW] at lane
  exact done lane hz (code t) exit_code (fun _ hr => .inl hr)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
