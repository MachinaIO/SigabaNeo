import ExpLUT.FlowPlan

/-! Register availability along every path in the original Lachesis thread relation. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- Exact operand requirements before resolving memory.
    No information about the value of loaded bytes occurs here. -/
def Ready (e : E) (s : S) : Line → Prop
  | .stop => True
  | .jump g _ => ∃ b, g.eval e s = some b
  | .alu op _ xs => ∃ vs, xs.mapM (s.val e) = some vs ∧
      xs.length = op.arity ∧ op.unspec vs = none
  | .ld _ _ _ x => ∃ v, s.val e x = some v
  | .st _ _ x xs => (∃ v, s.val e x = some v) ∧ ∃ vs, xs.mapM (s.val e) = some vs

structure Live (p : Plan) (s : S) : Prop where
  bound : s.pc < p.live.size
  fresh : s.fault = false
  good : Good s (need p.live s.pc)
  sound : Sound p.facts s s.pc

variable {p : Plan} {e : E} {s t : S} {l : Line} {out : StepOut Loc}

theorem Live.ready (h : Live p s) (e : E)
    (c : lineOK p.facts p.live s.pc l) : Ready e s l := by
  cases l <;> simp only [lineOK,Bool.and_eq_true,beq_iff_eq,Ready] at c ⊢
  · exact Good.eval e (h.good.weaken c.1.1)
  · obtain ⟨vs,hv⟩ := Good.values e (h.good.weaken c.1.1.2)
    exact ⟨vs,hv,c.1.1.1.1,allowed_total e c.1.1.1.2 c.1.1.1.1 hv⟩
  · exact Good.val e (h.good.weaken c.1.1)
  · have hc := Good.or.mp (h.good.weaken c.1)
    exact ⟨Good.val e hc.1,Good.values e hc.2⟩

theorem Live.fetch (h : Live p s) (hc : p.check) (he : e.code = p.code) :
    ∃ l, p.rows[s.pc]? = some l ∧ e.code[s.pc]? = some l.ptx ∧
      lineOK p.facts p.live s.pc l ∧ Ready e s l := by
  have len : p.live.size = p.rows.length :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have b := h.bound
  rw [len] at b
  have get := List.getElem?_eq_getElem b
  have ok := Plan.checked hc get
  exact ⟨_,get,by rw [he,Plan.code,List.getElem?_map,get]; rfl,ok,h.ready e ok⟩

theorem load_control (s : S) (ds : List Reg) (cs : List (Val × Nat)) :
    (load s ds cs).pc = s.pc ∧ (load s ds cs).fault = s.fault := by
  induction ds generalizing cs s with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    cases cs with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs => exact ih (s.set d c.2) cs

private theorem arrive {a j : Nat} (c : edge p.live a j) (pc : t.pc = j) (hf : t.fault = false)
    (h : Good t a) (hs : Sound p.facts t j) : Live p t := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at c
  exact ⟨pc ▸ c.1,hf,by rw [pc]; exact h.weaken c.2,by rw [pc]; exact hs⟩

/-- Every legal instruction step, even one with arbitrary numeric memory choices,
    preserves the register invariant or terminates normally. -/
theorem Live.advance (h : Live p s) (c : lineOK p.facts p.live s.pc l)
    (st : ∃ u : Choice l.ptx.2, step e s l.ptx.1 l.ptx.2 u = some (out,t)) :
    (out = done ∧ t.pc = e.code.length ∧ t.fault = false) ∨ Live p t := by
  have rd := h.ready e c
  have hf := h.fresh
  cases l <;> simp only [Line.ptx,lineOK,Bool.and_eq_true,beq_iff_eq,carry,Ready] at c st rd <;>
    obtain ⟨u,st⟩ := st
  · simp [step,hf,Guard.eval,Instr.step] at st
    obtain ⟨rfl,rfl⟩ := st
    exact .inl ⟨rfl,rfl,rfl⟩
  · rename_i g j
    obtain ⟨b,hg⟩ := rd
    right
    cases b
    · have cc : carry p.facts p.live s.pc (need p.live s.pc ||| gift p.facts s.pc g) (s.pc+1) := by
        cases g with
        | none => simp [Guard.eval] at hg
        | some _ => simpa only [Option.isNone_some,Bool.false_or,carry,Bool.and_eq_true] using c.2
      obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp cc
      simp [step,hf,hg] at st
      obtain ⟨_,rfl⟩ := st
      exact arrive he rfl hf (Good.or.mpr ⟨h.good,h.sound.fall e hg⟩) (h.sound.go hi)
    · simp [step,hf,hg,Instr.step] at st
      obtain ⟨_,rfl⟩ := st
      exact arrive c.1.2.2 rfl rfl h.good (h.sound.go c.1.2.1)
  · rename_i op d xs
    change Nat at u
    obtain ⟨vs,hv,len,det⟩ := rd
    by_cases he : u = op.apply vs
    · subst u
      simp [step,hf,Guard.eval,Instr.step,hv,len,AluOp.gives,det] at st
      obtain ⟨_,rfl⟩ := st
      exact .inr (arrive c.2 rfl hf (h.good.write _ _) (h.sound.assign e h.good c.1.2 hv))
    · simp [step,hf,Guard.eval,Instr.step,hv,len,AluOp.gives,det,he] at st
  · rename_i sp k ds x
    change List (Val × Nat) at u
    obtain ⟨addr,hx⟩ := rd
    cases he : e.elems sp k ds.length addr with
    | none => simp [step,hf,Guard.eval,Instr.step,loadStep,hx,he] at st
    | some ls =>
      by_cases ok : u.length = ds.length ∧ ∀ v ∈ u, Loaded k v.1 v.2
      · simp [step,hf,Guard.eval,Instr.step,loadStep,hx,he,guard] at st
        rw [ite_eq_left ok] at st
        simp at st
        obtain ⟨_,rfl⟩ := st
        have hc := load_control s ds u
        exact .inr (arrive c.2.2 (congrArg Nat.succ hc.1) (hc.2.trans hf)
          (h.good.loaded ds u ok.1) ((h.sound.loaded ds u c.1.2).go c.2.1))
      · simp [step,hf,Guard.eval,Instr.step,loadStep,hx,he,guard] at st
        rw [ite_eq_right ok] at st
        contradiction
  · rename_i sp k x xs
    obtain ⟨⟨addr,hx⟩,vs,hv⟩ := rd
    cases he : e.elems sp k xs.length addr <;>
      simp [step,hf,Guard.eval,Instr.step,hx,he,hv] at st
    obtain ⟨_,rfl⟩ := st
    exact .inr (arrive c.2.2 rfl hf h.good (h.sound.go c.2.1))

theorem Live.valid (h : Live p s) (hc : p.check) (he : e.code = p.code)
    (st : Valid e s out t) :
    (out = done ∧ t.pc = e.code.length ∧ t.fault = false) ∨ Live p t := by
  obtain ⟨l,_,hl,c,_⟩ := h.fetch hc he
  unfold Valid at st
  rw [hl] at st
  exact h.advance c st

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Live.ready
#print axioms Flow.Live.fetch
#print axioms Flow.load_control
#print axioms Flow.Live.advance
#print axioms Flow.Live.valid
end ExpLUT
