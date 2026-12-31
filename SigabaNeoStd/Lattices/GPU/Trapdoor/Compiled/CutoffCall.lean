import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffRun
import SigabaNeoStd.GPU.PTX.Block.Unpack
import SigabaNeoStd.GPU.PTX.Block.Choice

/-!
# Parameter passing at the five device calls to cutoff
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

open PtxSym.Block.Choice

/-- `src` names the eight words of the argument. The bucket is either
a register or the immediate zero. The optional carry register is the
one the PTX decoder invalidates on entry and return. -/
structure Call where
  site : Site
  first : ℕ
  src : ℕ → Reg
  bucket : Option Reg
  cc : Option Reg

def Call.input (f : Call) (i : ℕ) : Src Reg :=
  if i < 8 then .reg (f.src i) else f.bucket.elim (.imm 0) Src.reg

def Call.copyPc (f : Call) := f.site.entryPc + 1390 + (if f.cc.isSome then 1 else 0)

def Call.outReg (f : Call) (i : ℕ) := f.site.base+(1343+i)

def Call.Frame (f : Call) (s z : Thread) :=
  ∀ r < f.site.base, f.cc ≠ some r → z.regs r = s.regs r

def Call.Input (f : Call) (s : Thread) (r bucket : ℕ) :=
  s.fault = false ∧ s.pc = f.first ∧
  (∀ i < 8, s.regs (f.src i) = some (Fixed.word r i)) ∧
    f.bucket.elim (bucket = 0) (fun a => s.regs a = some bucket)

def Call.Output (f : Call) (s : Thread) (r bucket : ℕ) (z : Thread) :=
  z.fault = false ∧ z.pc = f.copyPc+48 ∧ f.Frame s z ∧
    ∀ i < 6, z.regs (f.outReg i) = some (Fixed.word (Fixed.cutoff r bucket) i)

/-- The decoder emits the invalidation only when the caller uses the carry
register. Both possible results must permit the rest of the computation. -/
def Carry (C : List PInstr) (a b : ℕ) : Option Reg → Prop
  | none => b = a
  | some r => C[a]? = some (none,.havoc 1 r []) ∧ b = a+1

structure Call.Listing (f : Call) (C : List PInstr) : Prop where
  below : ∀ i : Fin 8, f.src i < f.site.base
  key : f.bucket.elim True (fun a => a < f.site.base)
  cc : f.cc.elim True (fun a => a < f.site.base)
  args : Unpack.Listing C f.first 9 f.site.base f.input
  enter : Carry C (f.first+9) f.site.entryPc f.cc
  compute : Code f.site C
  leave : Unpack.Listing C (f.site.entryPc+1383) 6 (f.site.base+60)
    (fun i => .reg (f.site.base+(93+i)))
  jump : C[f.site.entryPc+1389]? = some (none,.bra (f.site.entryPc+1390))
  exit : Carry C (f.site.entryPc+1390) f.copyPc f.cc
  copy : At f.site.base (body 1390 48) C f.copyPc 48

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

variable {f : Call} {a b r bucket : ℕ} {H : Thread → Prop}

theorem Carry.pass (edge : Carry C a b f.cc) (hc : (P.env t).code = C)
    (small : f.cc.elim True (fun j => j < f.site.base))
    (safe : s.fault = false) (line : s.pc = a)
    (rest : ∀ z, z.fault = false → z.pc = b →
      (∀ j, f.cc ≠ some j → z.regs j = s.regs j) →
      (∀ j, f.site.base ≤ j → z.regs j = s.regs j) →
      Path P t R M N H z blank) :
    Path P t R M N H s blank := by
  cases e : f.cc with
  | none =>
    rw [e,Carry] at edge
    exact rest s safe (line.trans edge.symm) (fun _ _ => rfl) (fun _ _ => rfl)
  | some j =>
    rw [e,Carry] at edge
    rw [e] at small
    change j < f.site.base at small
    have insn : (P.env t).code[s.pc]? = some (none,.havoc 1 j []) := by
      rw [hc,line];exact edge.1
    apply Path.clobber safe insn
    intro v _
    apply rest (s.set j v).adv safe ((congrArg (·+1) line).trans edge.2.symm)
    · intro i hi
      have ne : i ≠ j := by rintro rfl;exact hi e
      simp [TState.set,TState.adv,ne]
    · intro i hi
      have ne : i ≠ j := (small.trans_le hi).ne'
      simp [TState.set,TState.adv,ne]

private def actual (r bucket i : ℕ) := if i < 8 then Fixed.word r i else bucket

theorem Call.arguments_run (code : f.Listing C) (hc : (P.env t).code = C)
    (h : f.Input s r bucket)
    (rest : ∀ z, Ready f.site z 0 (arguments r ++ bytes 32 bucket) →
      f.Frame s z → Path P t R M N H z blank) : Path P t R M N H s blank := by
  obtain ⟨safe,line,words,buck⟩ := h
  have read : ∀ i < 9, ∀ z : Thread, (∀ j, j < f.site.base ∨ f.site.base+4*9 ≤ j → z.regs j = s.regs j) →
      z.val (P.env t) (f.input i) = some (actual r bucket i) := by
    intro i _ z frame
    unfold input actual
    split
    next hi =>
      rw [TState.val,frame _ (.inl (code.below ⟨i,hi⟩)),words i hi]
    · have hb := code.key
      cases e : f.bucket with
      | none =>
        rw [e] at buck
        change bucket = 0 at buck
        rw [buck];rfl
      | some a =>
        rw [e] at buck hb
        change z.regs a = some bucket
        exact (frame _ (.inl hb)).trans buck
  obtain ⟨u,path,su,here,out,frame⟩ := Unpack.run
    (R := R) (M := M) (N := N) hc safe line code.args read
  refine Path.before path (code.enter.pass hc code.cc su here ?_)
  intro z sz pc aside saved
  refine rest z ⟨sz,pc,known_append.mpr ⟨?_,?_⟩⟩ ?_
  · rw [arguments,known_cells]
    intro i hi
    change z.regs (f.site.base+i) = _
    rw [saved _ (Nat.le_add_right _ _)]
    have h₁ : i/4 < 8 := by omega
    have step := out (i/4) (by omega) (i%4) (by omega)
    rw [Nat.add_assoc, Nat.div_add_mod i 4,actual,ite_eq_left h₁] at step
    exact step
  · rw [bytes,known_cells]
    intro i hi
    rw [saved _ (Nat.le_add_right _ _),← Nat.add_assoc]
    exact out 8 (by decide) i hi
  · exact fun j hj ne => (aside j ne).trans (frame _ (.inl hj))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
