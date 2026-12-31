import SigabaNeoStd.GPU.PTX.Block.Straight

/-! Exact evaluation of ALU blocks at arbitrary register offsets. -/

namespace PtxSym.Block.Straight
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ σ : File ℕ} {C body : List PInstr} {pc k b lo : ℕ}

def arg (ρ : File ℕ) : Src Reg → Option ℕ
  | .reg r => find ρ r
  | .imm n => some n
  | _ => none

def compute : Eval ℕ := fun ρ o args =>
  if args.length = o.arity then
    (args.mapM (arg ρ)).bind fun vs =>
      if (o.unspec vs).isNone then some (o.apply vs) else none
  else none

theorem compute_sound : Sound compute id b := by
  intro s ρ o args v h e ok
  unfold compute at ok
  split at ok
  next len =>
    obtain ⟨vs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next hu =>
      cases ok
      refine ⟨vs,len,?_,Option.isNone_iff_eq_none.mp hu,rfl⟩
      clear * - h read
      induction args generalizing vs with
      | nil => exact read
      | cons a args ih =>
        rw [List.mapM_cons] at read
        obtain ⟨x,hx,read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨xs,hxs,hr⟩ := Option.bind_eq_some_iff.mp read
        have hv : s.val e (shift b a) = some x := by
          cases a with
          | reg r => exact h r x hx
          | imm n => exact hx
          | _ => contradiction
        rw [List.map_cons,List.mapM_cons,hv,ih xs hxs]
        exact hr
    · contradiction
  · contradiction

/-- Listing relative to the reference allocation. `At` separately checks
every instruction against the actual decoded code for each use. -/
def localize (b : ℕ) : Src Reg → Src Reg
  | .reg r => .reg (r-b)
  | .disp r w j => .disp (r-b) w j
  | a => a

def relative (b : ℕ) : PInstr → PInstr
  | (none,.alu o r args) => (none,.alu o (r-b) (args.map (localize b)))
  | i => i

def Known (s : Thread) (b : ℕ) : File ℕ → Prop
  | [] => True
  | (r,v)::ρ => s.regs (b+r) = some v ∧ Known s b ρ

theorem Known.tracks (h : Known s b ρ) : Tracks id b s ρ := by
  apply Reads.tracks
  intro r v hv
  induction ρ with
  | nil => cases hv
  | cons a ρ ih =>
    obtain ⟨j,y⟩ := a
    rw [Known] at h
    rcases List.mem_cons.mp hv with e|e
    · cases e;exact h.1
    · exact ih h.2 e

def checkRegs (ρ : File ℕ) : File ℕ → Prop
  | [] => True
  | (r,v)::σ => find ρ r = some v ∧ checkRegs ρ σ

theorem tracks_known (h : Tracks id b s ρ) (ok : checkRegs ρ σ) : Known s b σ := by
  induction σ with
  | nil => trivial
  | cons a σ ih =>
    obtain ⟨j,y⟩ := a
    rw [checkRegs] at ok
    exact ⟨h _ _ ok.1,ih ok.2⟩

def Checked (body : List PInstr) (k lo : ℕ) (ρ σ : File ℕ) :=
  match scan compute (fun i => decide (lo ≤ i)) k body ρ with
  | some f => checkRegs f σ
  | none => False

theorem run (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc)
    (site : At b body C pc k) (ok : Checked body k lo ρ σ) (h : Known s b ρ) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = pc+k ∧
      Known z b σ ∧ ∀ a < b+lo, z.regs a = s.regs a := by
  unfold Checked at ok
  split at ok
  next f he =>
    rw [← hc,← line] at site
    obtain ⟨z,path,hz,loc,hf,frame⟩ :=
      scan_sound (R := R) (M := M) (N := N) compute_sound h.tracks safe site he
    refine ⟨z,path,hz,loc.trans (by rw [line]),tracks_known hf ok,fun a ha => frame a ?_⟩
    exact fun i hi => (ha.trans_le (Nat.add_le_add_left (of_decide_eq_true hi) b)).ne
  · contradiction

theorem jump {test dest x : ℕ} {pos : Bool}
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc)
    (site : C[pc]? = some (some (test,pos),.bra dest)) (h : s.regs test = some x) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧
      z.pc = (if (x != 0) == pos then dest else pc+1) ∧ z.regs = s.regs := by
  rw [← hc,← line] at site
  have ready : ∀ sc, ¬ reached (P.env t) s sc := fun sc => by cases sc <;> simp [reached,site]
  cases he : ((x != 0) == pos)
  · exact ⟨_,Lane.pure ready (ptx_step_bra_fall safe site
      (by simp only [Guard.eval,TState.val,h,Option.map_some,he])),safe,congrArg (·+1) line,rfl⟩
  · exact ⟨_,Lane.pure ready (ptx_step_bra_taken safe site
      (by simp only [Guard.eval,TState.val,h,Option.map_some,he])),safe,rfl,rfl⟩

end PtxSym.Block.Straight
