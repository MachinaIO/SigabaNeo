import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows
import SigabaNeoStd.GPU.PTX.Block.Sequence

/-!
# Clearing the gadget rows of one coefficient in `gadget_kernel`

After the atomic status update at instruction 5036 a lane writes zero to its
word of each of the 31 gadget rows. Instruction 5037 puts the constant zero
in register 4507 and instructions 5038 to 5068 are the unrolled stores
through register 23, the address of the output word of the coefficient. The
lane arrives at instruction 5069 with every other register unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Clear
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine launch coeff rows Active)
open Row (count word span word_fits)

variable {p : Params} {t : Id p} {s : Thread} {ρ : SymRegs} {R : WriteSet} {M N : Mem}
  {n i : ℕ}

/-- The 31 fields of 8 bytes that the lane clears. -/
def cleared (t : Id p) : WriteSet := fun l => ∃ i < count, p.out.field 8 (word t i) l

/-- Registers after the stores: only register 4507 is new. -/
def regs (ρ : SymRegs) : SymRegs := (4507,0)::ρ

theorem look_regs {r : ℕ} (h : r ≠ 4507) : look (regs ρ) r = look ρ r := by
  have e : Nat.beq 4507 r = false := by
    cases hb : Nat.beq 4507 r
    · rfl
    · exact (h (Nat.eq_of_beq_eq_true hb).symm).elim
  rw [regs,look,e]
  rfl

/-! The two lookups below walk more than 5000 instructions of the decoded body. -/

set_option maxRecDepth 32768 in
theorem zeroCode : gadget_kernel.body[5037]? = some (none,.alu .mov 4507 [.imm 0]) := rfl

set_option maxRecDepth 32768 in
theorem storeCode (hi : i < count) :
    gadget_kernel.body[5038+i]? = some (none,.st .weak (.sp .global) 8
      (.disp 23 64 (Int.ofNat (1114112+8192*i))) [.reg 4507]) := by
  unfold count at hi
  interval_cases i <;> rfl

/-- The physical store of zero to a word of `out->x`. -/
theorem zeroStore (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (t : Id p) (hi : 8*i+8 ≤ n) (zero : p.out.initialized N 8 i 0) :
    Store ((machine p).env t) N (.sp .global) 8 (addPtr p.out.addr (8*i)).toNat
      (0 : UInt64).toNat (p.out.field 8 i) := by
  refine Store.of_map (Buffer.address fit admit Entry.globals (.inr rfl) hi t) ?_
    (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · intro j hj
    exact zero.2 j hj

theorem address (t : Id p) (i : ℕ) :
    addPtr p.out.addr (8*coeff t)+UInt64.ofNat (1114112+8192*i) =
      addPtr p.out.addr (8*word t i) := by
  unfold addPtr
  rw [UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold word rows
  omega

/-- Instruction 5037: the constant zero. -/
theorem zero (hs : Abs s 5037 ρ) :
    ∃ a, Lane (machine p) t R M N s a blank ∧ Abs a 5038 (regs ρ) := by
  have hc : ((machine p).env t).code[s.pc]? = some (none,.alu .mov 4507 [.imm 0]) := by
    rw [Entry.code t,hs.2.1]
    exact zeroCode
  have hv : eval .mov [(0 : UInt64)] = some 0 := rfl
  have operands : sources ρ [.imm 0] = some [0] := rfl
  obtain ⟨val,unspec,arity⟩ := eval_ok hv
  obtain ⟨vals,len⟩ := sources_ok (P := machine p) (t := t) hs (Entry.window t) operands
  have step := ptx_step_alu hs.1 hc (len.trans arity) vals unspec
  rw [val] at step
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) step,hs.set 4507 0⟩

/-- Instruction `5038+i`: the store of zero to the word of row `i`. -/
theorem put (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hi : i < count) (hn : 8*word t i+8 ≤ n)
    (ptr : look ρ 23 = some (addPtr p.out.addr (8*coeff t)))
    (value : look ρ 4507 = some 0)
    (zero : p.out.initialized N 8 (word t i) 0) (hs : Abs s (5038+i) ρ) :
    ∃ a, Lane (machine p) t R M N s a (p.out.field 8 (word t i)) ∧ Abs a (5038+(i+1)) ρ := by
  have hc : ((machine p).env t).code[s.pc]? = some (none,.st .weak (.sp .global) 8
      (.disp 23 64 (Int.ofNat (1114112+8192*i))) [.reg 4507]) := by
    rw [Entry.code t,hs.2.1]
    exact storeCode hi
  have hx : src ρ (.disp 23 64 (Int.ofNat (1114112+8192*i))) =
      some (addPtr p.out.addr (8*word t i)) := by
    change (look ρ 23).map (fun x => off x (1114112+8192*i)) = _
    rw [ptr,Option.map_some,off_eq,address]
  have hb : src ρ (.reg 4507) = some 0 := value
  exact ⟨_,Lane.store hs.1 hc (src_ok hs (Entry.window t) hx) (src_ok hs (Entry.window t) hb)
    (zeroStore fit admit t hn zero),hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩

/-- Instructions 5037 to 5068: an active lane clears its word of each gadget
row and keeps every register of `ρ` other than 4507. The read set and the
memory before the stores are arbitrary, and the write set is exactly the 31
cleared fields. -/
theorem run (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : span ≤ n)
    (ptr : look ρ 23 = some (addPtr p.out.addr (8*coeff t)))
    (zeros : ∀ i < count, p.out.initialized N 8 (word t i) 0) (hs : Abs s 5037 ρ) :
    ∃ z, Lane (machine p) t R M N s z (cleared t) ∧ Abs z 5069 (regs ρ) := by
  obtain ⟨b,first,hb⟩ := zero (t := t) (R := R) (M := M) (N := N) hs
  obtain ⟨z,rest,hz⟩ := Lane.mapStores (P := machine p) (t := t) (R := blank) (M := M)
    (N := N) (n := count) (fun j c => Abs c (5038+j) (regs ρ))
    (fun j => p.out.field 8 (word t j))
    (fun j hj c hc => put fit admit hj (word_fits a hj hn)
      ((look_regs (by decide)).trans ptr) rfl (zeros j hj) hc)
    (fun _ _ _ _ h => h) hb
  exact ⟨z,first.publish rest,hz⟩

/-- The same lane with the registers that the epilogue needs: `tid.x` in
register 2 and the output address in register 23 survive the stores. -/
theorem finish {x : UInt64} (fit : p.out.Fits p.heap n)
    (admit : (launch p).Admits gadget_kernel) (a : Active t) (hn : span ≤ n)
    (tid : look ρ 2 = some x)
    (ptr : look ρ 23 = some (addPtr p.out.addr (8*coeff t)))
    (zeros : ∀ i < count, p.out.initialized N 8 (word t i) 0) (hs : Abs s 5037 ρ) :
    ∃ z, Lane (machine p) t R M N s z (cleared t) ∧ Abs z 5069 (regs ρ) ∧
      look (regs ρ) 2 = some x ∧
      look (regs ρ) 23 = some (addPtr p.out.addr (8*coeff t)) ∧
      look (regs ρ) 4507 = some 0 := by
  obtain ⟨z,lane,hz⟩ := run (R := R) (M := M) fit admit a hn ptr zeros hs
  exact ⟨z,lane,hz,(look_regs (by decide)).trans tid,(look_regs (by decide)).trans ptr,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Clear
