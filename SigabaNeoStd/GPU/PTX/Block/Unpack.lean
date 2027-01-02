import SigabaNeoStd.GPU.PTX.Block.Lane
import SigabaNeoStd.GPU.PTX.Sym

/-! Byte registers used by the PTX call and return conventions. -/

namespace PtxSym.Block.Unpack
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1250000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {b pc n x : ℕ} {a : Src Reg} {C : List PInstr}

def quad (b : ℕ) : List Reg := [b,b+1,b+2,b+3]

private def put (s : Thread) (b x : ℕ) : Thread :=
  ((((s.set b (bits x 0 8)).set (b+1) (bits x 8 8)).set (b+2) (bits x 16 8)).set
    (b+3) (bits x 24 8)).adv

private theorem step4 (safe : s.fault = false)
    (line : (P.env t).code[s.pc]? = some (none,.unpack 8 (quad b) a))
    (read : s.val (P.env t) a = some x) :
    Lane P t R M N s (put s b x) blank := by
  refine Lane.pure (fun sc => by cases sc <;> simp [reached,line]) ?_
  simp [Valid,line,Lachesis.step,Instr.step,safe,Guard.eval,read,quad,put,recPure]

private theorem keep {r : ℕ} (h : r < b ∨ b+4 ≤ r) :
    (put s b x).regs r = s.regs r := by
  simp only [put,TState.adv,TState.set]
  have h₀ : r ≠ b := by omega
  have h₁ : r ≠ b+1 := by omega
  have h₂ : r ≠ b+2 := by omega
  have h₃ : r ≠ b+3 := by omega
  simp only [h₀,h₁,h₂,h₃,ite_false]

private theorem wrote {j : ℕ} (h : j < 4) :
    (put s b x).regs (b+j) = some (bits x (8*j) 8) := by
  interval_cases j <;> simp [put,TState.adv,TState.set]

def Listing (C : List PInstr) (pc n b : ℕ) (src : ℕ → Src Reg) :=
  ∀ i < n, C[pc+i]? = some (none,.unpack 8 (quad (b+4*i)) (src i))

/-- `inputs` refers to each source at its read, permitting immediates
and repeated sources. Destinations form a consecutive byte array. -/
theorem run {src : ℕ → Src Reg} {word : ℕ → ℕ}
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc)
    (code : Listing C pc n b src)
    (inputs : ∀ i < n, ∀ a : Thread, (∀ r, r < b ∨ b+4*n ≤ r → a.regs r = s.regs r) →
      a.val (P.env t) (src i) = some (word i)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = pc+n ∧
      (∀ i < n, ∀ (j : ℕ), j < 4 → z.regs (b+4*i+j) = some (bits (word i) (8*j) 8)) ∧
      ∀ r, r < b ∨ b+4*n ≤ r → z.regs r = s.regs r := by
  let I := fun (k : ℕ) (a : Thread) => a.fault = false ∧ a.pc = pc+k ∧
    (∀ i < k, ∀ (j : ℕ), j < 4 → a.regs (b+4*i+j) = some (bits (word i) (8*j) 8)) ∧
    ∀ r, r < b ∨ b+4*k ≤ r → a.regs r = s.regs r
  have start : I 0 s := ⟨safe,line,by omega,fun _ _ => rfl⟩
  have go : ∀ k < n, ∀ a, I k a → ∃ u, Lane P t R M N a u blank ∧ I (k+1) u := by
    rintro k hk a ⟨ha,loc,regs,frame⟩
    have step := step4 (R := R) (M := M) (N := N) ha
      (show (P.env t).code[a.pc]? = some (none,.unpack 8 (quad (b+4*k)) (src k)) by
        rw [hc,loc];exact code k hk)
      (inputs k hk a (fun i hi => frame i (by omega)))
    refine ⟨_,step,ha,congrArg (·+1) loc,?_,?_⟩
    · intro i hi j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · have bl : b+4*i+j < b+4*k := by omega
        exact (keep (.inl bl)).trans (regs i lt j hj)
      · exact wrote hj
    · intro r hr
      exact (keep (r := r) (b := b+4*k) (by omega)).trans (frame r (by omega))
  exact Lane.loop I go start

end PtxSym.Block.Unpack
