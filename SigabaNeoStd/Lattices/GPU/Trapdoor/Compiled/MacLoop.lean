import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacSite

/-!
# The counted loop of 224 truncated squares
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

set_option exponentiation.threshold 512

variable {p : Shape} {d : Data p} {s : Thread}

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr}

def Site.again (c : Site) : Reg := c.base + 1318

structure Site.Control (c : Site) (C : List PInstr) : Prop where
  inc : C[c.entryPc+1337]? =
    some (none,.alu (.add 32) c.counter [.reg c.counter,.imm 1])
  cmp : C[c.entryPc+1338]? =
    some (none,.alu (.setp .ne 32 true) c.again [.reg c.counter,.imm 224])
  jump : C[c.entryPc+1339]? = some (some (c.again,true),.bra (c.entryPc+489))

private theorem ne {k : ℕ} (hk : k ≤ 224) :
    (AluOp.setp .ne 32 true).apply [k,224] = if k < 224 then 1 else 0 := by
  have hl : k < 2^32 := by omega
  have hs : k < 2^(32-1) := by omega
  have he : Lachesis.toInt 32 k = k := by
    unfold Lachesis.toInt
    rw [Nat.mod_eq_of_lt hl,ite_eq_left hs]
  change (if Cmp.ne.on 32 true k 224 then 1 else 0) = _
  have hn : Lachesis.toInt 32 224 = 224 := by decide
  simp [Cmp.on,Cmp.test,he,hn]
  split <;> split <;> omega

def Site.afterTest (c : Site) (s : Thread) (k : ℕ) :=
  let u := ((s.set c.counter k).adv.set c.again (if k < 224 then 1 else 0)).adv
  {u with pc := if k < 224 then c.entryPc+489 else c.entryPc+1340}

private theorem control_run {k : ℕ} (hk : k < 224) (code : c.Control C)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.entryPc+1337)
    (h : s.regs c.counter = some k) :
    Lane P t R M N s (c.afterTest s (k+1)) blank := by
  have l : (P.env t).code[s.pc]? = some (none,.alu (.add 32) c.counter [.reg c.counter,.imm 1]) := by
    rw [hc,line];exact code.inc
  have lhs := ptx_step_alu (vals := [k,1]) safe l rfl (by simp [TState.val,h]) rfl
  have add : (AluOp.add 32).apply [k,1] = k+1 := Nat.mod_eq_of_lt (by omega)
  rw [add] at lhs
  let a := (s.set c.counter (k+1)).adv
  have one : Lane P t R M N s a blank :=
    Lane.pure (fun sc => by cases sc <;> simp [reached,l]) lhs
  have l' : (P.env t).code[a.pc]? = some (none,
      .alu (.setp .ne 32 true) c.again [.reg c.counter,.imm 224]) := by
    rw [hc,show a.pc = c.entryPc+1338 by change s.pc+1 = _; rw [line]]
    exact code.cmp
  have rhs := ptx_step_alu (vals := [k+1,224]) (s := a) safe l' rfl
    (by simp [TState.val,a,TState.adv,TState.set]) rfl
  rw [ne hk] at rhs
  let b := (a.set c.again (if k+1 < 224 then 1 else 0)).adv
  have two : Lane P t R M N a b blank :=
    Lane.pure (fun sc => by cases sc <;> simp [reached,l']) rhs
  have l'' : (P.env t).code[b.pc]? = some (some (c.again,true),.bra (c.entryPc+489)) := by
    rw [hc,show b.pc = c.entryPc+1339 by change s.pc+1+1 = _; rw [line]]
    exact code.jump
  have ready : ∀ sc, ¬ reached (P.env t) b sc := fun sc => by cases sc <;> simp [reached,l'']
  refine one.before (two.before ?_)
  by_cases hl : k+1 < 224
  · change Lane P t R M N b {b with pc := if k+1 < 224 then _ else _} blank
    rw [ite_eq_left hl]
    exact Lane.pure ready (ptx_step_bra_taken safe l''
      (by simp [Guard.eval,TState.val,b,TState.adv,TState.set,hl]))
  · have pc : b.pc+1 = c.entryPc+1340 := by change s.pc+1+1+1 = _; rw [line]
    change Lane P t R M N b {b with pc := if k+1 < 224 then _ else _} blank
    rw [ite_eq_right hl,← pc]
    exact Lane.pure ready (ptx_step_bra_fall safe l''
      (by simp [Guard.eval,TState.val,b,TState.adv,TState.set,hl]))

private theorem reg_keep {s : Thread} {a k : ℕ} (h : a ≠ c.counter) (h' : a ≠ c.again) :
    (c.afterTest s k).regs a = s.regs a := by
  simp [Site.afterTest,TState.adv,TState.set,h,h']

theorem Site.loop {y : ℕ} (ok : c.checked C = true) (code : c.Control C)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.entryPc+489)
    (start : s.regs c.counter = some 0) (inputs : c.Words s y) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.entryPc+1340 ∧
      c.Words z (Fixed.square^[224] y) True ∧ ∀ a < c.base+454, z.regs a = s.regs a := by
  let I := fun (k : ℕ) (a : Thread) => a.fault = false ∧
    a.pc = (if k < 224 then c.entryPc+489 else c.entryPc+1340) ∧
    a.regs c.counter = some k ∧ c.Words a (Fixed.square^[k] y) (0 < k) ∧
    ∀ r < c.base+454, a.regs r = s.regs r
  have init : I 0 s := ⟨safe,line,start,by simpa using inputs,fun _ _ => rfl⟩
  have step : ∀ j < 224, ∀ a, I j a → ∃ b, Lane P t R M N a b blank ∧ I (j+1) b := by
    rintro j hj a ⟨sa,pc,cnt,words,keep⟩
    rw [ite_eq_left hj] at pc
    obtain ⟨z,path,hz,last,out,frame⟩ :=
      c.square_run (R := R) (M := M) (N := N) ok hc sa pc words
    have back := control_run (R := R) (M := M) (N := N) hj code hc hz last
      ((frame _ (.inr rfl)).trans cnt)
    refine ⟨_,path.before back,hz,rfl,?_,?_,?_⟩
    · have h : c.counter ≠ c.again := by
        intro eq
        exact absurd (Nat.add_left_cancel eq) (by decide)
      simp [afterTest,TState.adv,TState.set,h]
    · rw [Function.iterate_succ_apply']
      obtain ⟨e,h,regs,pair⟩ := out
      refine ⟨e,h,fun i hi => ?_,fun _ => pair trivial⟩
      have ha : c.limb i ≠ c.counter := by
        intro eq
        unfold limb at eq
        have hv := Nat.add_left_cancel eq
        split_ifs at hv <;> omega
      have hb : c.limb i ≠ c.again := by
        intro eq
        unfold limb at eq
        have hv := Nat.add_left_cancel eq
        split_ifs at hv <;> omega
      exact (reg_keep ha hb).trans (regs i hi)
    · intro r hr
      have ha : r ≠ c.counter :=
        (hr.trans_le (Nat.add_le_add_left (by decide : 454 ≤ 479) _)).ne
      have hb : r ≠ c.again :=
        (hr.trans_le (Nat.add_le_add_left (by decide : 454 ≤ 1318) _)).ne
      exact (reg_keep ha hb).trans ((frame _ (.inl hr)).trans (keep r hr))
  obtain ⟨z,path,hz,pc,_,out,frame⟩ := Lane.loop I step init
  exact ⟨z,path,hz,pc,by simpa using out,frame⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
