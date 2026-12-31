import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLayout

/-!
# Instructions 5069 to 5091 of `gadget_kernel`

The output loop starts from the three special registers alone. Instructions
5069 to 5090 reload the workspace, proposal and output pointers, form the
coefficient index again and leave the addresses of row 3 of the proposal,
of the residues and of the output in registers 4523, 4527 and 4528, with
the row counter zero in register 4529. Instruction 5091 enters the loop at
instruction 5115.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff rows Active Bounded machine)
variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread}

theorem loopJump : gadget_kernel.body[5091]? = some (none,.bra 5115) := rfl

/-- The coefficient index as instructions 5070 to 5081 form it again. -/
theorem index (h : Bounded p) (t : Id p) :
    low32 (low32 (shrw 32 (low32 (u t.1.val * 64 + u t.2.val)) (UInt64.ofNat 3) +
      UInt64.ofNat 139264)) + UInt64.ofNat 18446744073709412352 = u (coeff t) := by
  have hc := Entry.coeff_small h t
  rw [Entry.threadWord h t,Entry.coeffWord h t,Entry.rowWord h t,
    low32_ofNat (by unfold rows; omega),← UInt64.ofNat_add]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat']
  unfold rows
  omega

theorem scale (h : Bounded p) (t : Id p) {k : ℕ} (hk : k ≤ 3) :
    shl64 (u (coeff t)) (UInt64.ofNat k) = u (2^k*coeff t) := by
  have hc := Entry.coeff_small h t
  rw [shl64]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat',UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show coeff t < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  change coeff t <<< (k % 2^32).min 64 % 2^64 % 2^64 = 2^k*coeff t % 2^64
  rw [Nat.mod_eq_of_lt (show k < 2^32 by omega),show k.min 64 = k from Nat.min_eq_left (by omega),
    Nat.shiftLeft_eq,Nat.mod_mod,Nat.mul_comm]

/-- The address of row 3 in a buffer of 64-bit rows. -/
theorem rowAddress (h : Bounded p) (t : Id p) (b : ℕ) :
    u b + (shl64 (u (coeff t)) (UInt64.ofNat 3) + UInt64.ofNat 1138688) =
      addPtr b (8*Row.word t (0+3)) := by
  rw [scale h t (Nat.le_refl 3),addPtr,← UInt64.ofNat_add]
  congr 2
  unfold Row.word rows
  omega

theorem residueAddress (h : Bounded p) (t : Id p) :
    u p.work.addr + shl64 (u (coeff t)) (UInt64.ofNat 2) + UInt64.ofNat 2805760 =
      addPtr p.work.addr (4*residue t (0+3)) := by
  rw [scale h t (by decide),addPtr,UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold residue first
  omega

/-- Instructions 5069 to 5090 on any memory that returns the three pointer
arguments. -/
theorem arrange (h : Bounded p)
    (hw : Load ((machine p).env t) R M (.sp .param) 8 1048576 (u p.work.addr).toNat)
    (hd : Load ((machine p).env t) R M (.sp .param) 8 262144 (u p.draw.addr).toNat)
    (ho : Load ((machine p).env t) R M (.sp .param) 8 1310720 (u p.out.addr).toNat)
    (hs : Abs s 5069 (Entry.initial t)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5091 (pointers t 0) :=
  straight (R := R) (M := M) (N := N) hs (Entry.code t) (Entry.window t) 22
    [u p.work.addr,u p.draw.addr,u p.out.addr] (pointers t 0) rfl
    ⟨hw,hd,ho,congrArg some (by rw [index h t,rowAddress h t]),
      congrArg some (by rw [index h t,residueAddress h t]),
      congrArg some (by rw [index h t,rowAddress h t]),rfl,trivial⟩

/-- Instructions 5069 to 5091: a lane that holds only the special registers
reaches the output loop with the pointers of the first row group. -/
theorem setup (h : Bounded p) (work : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (_a : Active t) (hs : Abs s 5069 (Entry.initial t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5115 (pointers t 0) := by
  obtain ⟨b,first,hb⟩ := arrange (R := R) (N := N) h (Entry.readWork work ro t)
    (Entry.readDraw h ro t) (Entry.readOut h ro t) hs
  obtain ⟨z,last,hz⟩ := branch (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) hb (Entry.code t) loopJump rfl
  exact ⟨z,first.before last,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
