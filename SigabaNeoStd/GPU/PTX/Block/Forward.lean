import SigabaNeoStd.GPU.PTX.Block.Numbers

/-! Straight-line evaluation with forward predicate branches. The stop
address is checked even if a branch skips the last instruction. -/

namespace PtxSym.Block.Straight

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ σ : File ℕ} {C body : List PInstr} {pc k stop : ℕ}
  {permit : Reg → Bool}

def forward (permit : Reg → Bool) (stop : ℕ) :
    ℕ → ℕ → List PInstr → File ℕ → Option (File ℕ)
  | 0, pc, _, ρ => if pc = stop then some ρ else none
  | k+1, pc, code, ρ =>
    if pc = stop then some ρ else
    match code with
    | (none,.alu o r args)::cs =>
      if permit r then
        (compute ρ o args).bind fun v => forward permit stop k (pc+1) cs ((r,v)::ρ)
      else none
    | (some (p,pos),.bra d)::cs =>
      (find ρ p).bind fun x =>
        let q := if (x != 0) == pos then d else pc+1
        if pc < q then forward permit stop k q (cs.drop (q-(pc+1))) ρ else none
    | _ => none

theorem forward_sound (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc)
    (site : C.drop pc = body) (ok : forward permit stop k pc body ρ = some σ)
    (h : Tracks id 0 s ρ) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = stop ∧
      Tracks id 0 z σ ∧ ∀ a, permit a = false → z.regs a = s.regs a := by
  induction k generalizing pc s body ρ with
  | zero =>
    rw [forward] at ok
    split at ok
    · cases ok
      exact ⟨_,Lane.nil s,safe,line.trans (by assumption),h,fun _ _ => rfl⟩
    · contradiction
  | succ k ih =>
    rw [forward.eq_def] at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact ⟨_,Lane.nil s,safe,line.trans (by assumption),h,fun _ _ => rfl⟩
    split at ok
    next o r args cs =>
      split at ok
      next pass =>
        obtain ⟨v,step,ok⟩ := Option.bind_eq_some_iff.mp ok
        have loc : At 0 ((none,.alu o r args)::cs) (P.env t).code s.pc 1 := by
          rw [← site,hc,line]
          exact localAt _ _ _
        have one : scan compute permit 1 ((none,.alu o r args)::cs) ρ = some ((r,v)::ρ) := by
          simp [scan,pass,step]
        obtain ⟨u,path,hu,lp,tr,hold⟩ :=
          scan_sound (R := R) (M := M) (N := N) compute_sound h safe loc one
        rw [line] at lp
        have more : C.drop (pc+1) = cs := by rw [← List.drop_drop,site];rfl
        obtain ⟨z,tail,hz,pz,reg,keep⟩ := ih hu lp more ok tr
        refine ⟨z,path.before tail,hz,pz,reg,?_⟩
        intro a ha
        rw [keep a ha]
        exact hold a fun i hi eq => by simp only [Nat.zero_add] at eq;subst i;rw [ha] at hi;cases hi
      · contradiction
    next p pos d cs =>
      obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
      have instr : C[pc]? = some (some (p,pos),.bra d) := by
        rw [← Nat.add_zero pc,← List.getElem?_drop,site];rfl
      have read := h _ _ hx
      simp only [Nat.zero_add,id_eq] at read
      obtain ⟨u,path,hu,lp,reg⟩ := jump (R := R) (M := M) (N := N) hc safe line instr read
      rw [← lp] at ok
      split at ok
      next fwd =>
        have more : C.drop u.pc = cs.drop (u.pc-(pc+1)) := by
          have rest : C.drop (pc+1) = cs := by rw [← List.drop_drop,site];rfl
          rw [← rest,List.drop_drop,Nat.add_sub_of_le (by omega)]
        have tr : Tracks id 0 u ρ := fun i v hv => (congrFun reg _).trans (h i v hv)
        obtain ⟨z,tail,hz,pz,tz,keep⟩ := ih hu rfl more ok tr
        exact ⟨z,path.before tail,hz,pz,tz,fun a ha => (keep a ha).trans (congrFun reg a)⟩
      · contradiction
    · contradiction

def Forward (C : List PInstr) (pc stop : ℕ) (permit : Reg → Bool) (ρ σ : File ℕ) :=
  match forward permit stop (stop-pc) pc (C.drop pc) ρ with
  | some f => checkRegs f σ
  | none => False

theorem Forward.run (ok : Forward C pc stop permit ρ σ)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc)
    (h : Known s 0 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = stop ∧
      Known z 0 σ ∧ ∀ a, permit a = false → z.regs a = s.regs a := by
  unfold Forward at ok
  split at ok
  next f he =>
    obtain ⟨z,path,hz,loc,hf,frame⟩ :=
      forward_sound (R := R) (M := M) (N := N) hc safe line rfl he h.tracks
    exact ⟨z,path,hz,loc,tracks_known hf ok,frame⟩
  · contradiction

end PtxSym.Block.Straight
