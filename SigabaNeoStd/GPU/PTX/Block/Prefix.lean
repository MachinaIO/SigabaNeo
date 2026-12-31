import SigabaNeoStd.GPU.PTX.Block.Numbers

/-! Read-only instruction sequences with an explicit final register state.
These rules expose operand values and their definedness, and keep the
whole register file available at the end of a loop iteration. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

structure Prefix {T : Type} (P : Machine T) (t : T) (R : Loc → Prop) (M N : Mem)
    (C : List PInstr) (s : Thread) (pc : ℕ) (z : Thread) : Prop where
  code : (P.env t).code = C
  path : Lane P t R M N s z blank
  safe : z.fault = false
  line : z.pc = pc

namespace Prefix

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s z : Thread} {C : List PInstr} {pc : ℕ} {i : PInstr} {r : Reg}

theorem start (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc) :
    Prefix P t R M N C s pc s := ⟨hc,Lane.nil _,safe,line⟩

theorem next (h : Prefix P t R M N C s pc z) (atPC : C[pc]? = some i) :
    (P.env t).code[z.pc]? = some i := by rw [h.code,h.line,atPC]

theorem alu (h : Prefix P t R M N C s pc z) {o : AluOp} {xs : List (Src Reg)}
    (atPC : C[pc]? = some (none,.alu o r xs)) (vs : List ℕ) (v : ℕ)
    (len : xs.length = o.arity) (read : xs.mapM (z.val (P.env t)) = some vs)
    (spec : o.unspec vs = none) (eq : o.apply vs = v) :
    Prefix P t R M N C s (pc+1) (z.set r v).adv := by
  have line := h.next atPC
  have step := ptx_step_alu h.safe line len read spec
  rw [eq] at step
  exact ⟨h.code,h.path.before (Lane.pure
    (fun sc => by cases sc <;> simp [reached,line]) step),h.safe,congrArg (·+1) h.line⟩

theorem mov (h : Prefix P t R M N C s pc z) {a : Src Reg}
    (atPC : C[pc]? = some (none,.alu .mov r [a])) (v : ℕ)
    (read : z.val (P.env t) a = some v) :
    Prefix P t R M N C s (pc+1) (z.set r v).adv :=
  h.alu atPC [v] v rfl (by simp [read]) rfl rfl

theorem load (h : Prefix P t R M N C s pc z) {sp : Win} {w addr v : ℕ} {a : Src Reg}
    (atPC : C[pc]? = some (none,.ld .weak sp w [r] a)) (mem : Load (P.env t) R M sp w addr v)
    (read : z.val (P.env t) a = some addr) :
    Prefix P t R M N C s (pc+1) (z.set r v).adv :=
  ⟨h.code,h.path.before (Lane.load h.safe (h.next atPC) read mem),h.safe,congrArg (·+1) h.line⟩

theorem jump (h : Prefix P t R M N C s pc z) {d : ℕ} {g : Guard Reg}
    (atPC : C[pc]? = some (g,.bra d)) (take : g.eval (P.env t) z = some true) :
    Prefix P t R M N C s d {z with pc := d} := by
  have line := h.next atPC
  exact ⟨h.code,h.path.before (Lane.pure (fun sc => by cases sc <;> simp [reached,line])
    (ptx_step_bra_taken h.safe line take)),h.safe,rfl⟩

theorem skip (h : Prefix P t R M N C s pc z) {d : ℕ} {g : Guard Reg}
    (atPC : C[pc]? = some (g,.bra d)) (fall : g.eval (P.env t) z = some false) :
    Prefix P t R M N C s (pc+1) z.adv := by
  have line := h.next atPC
  exact ⟨h.code,h.path.before (Lane.pure (fun sc => by cases sc <;> simp [reached,line])
    (ptx_step_bra_fall h.safe line fall)),h.safe,congrArg (·+1) h.line⟩

end Prefix

end PtxSym.Block
