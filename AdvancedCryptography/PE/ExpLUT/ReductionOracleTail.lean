import PE.ExpLUT.ReductionOracleWrite

/-!
# The replaced oracle nodes: the end of an answer

`run_ansTail`: from a store `Post` (the encoding of the new state, except for the answer buffers),
writing the answer and `clear2` write the answer into the adversary's output regions as the
adversary's oracle node does (`WR`), and leave the encoding of the new state.
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false
set_option linter.deprecated false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib
open SigabaNeo.Circuit.Ports (WR shOut)

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- The buffers zeroed by `clear2`. -/
def clr2 : List Buffer := (scratch C).filter fun b => ansNames.contains b.name

theorem mem_clr2 {x : String} (hx : x ∈ (clr2 C).map (·.name)) : x = "r.ans" ∨ x = "r.al" ∨ x = "r.l" := by
  simp only [clr2, List.mem_map, List.mem_filter] at hx
  obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hx
  simpa [ansNames] using hb

theorem raw_mem_scratch {x : String} {b : Buffer} (h : ownRaw.buffers.find? (·.name == x) = some b)
    (hk : (keptNames.map (rp ++ ·)).contains (rp ++ x) = false) :
    (⟨rp ++ x, .const (b.length.eval C.κ C.oenv), .const (b.width.eval C.κ C.oenv)⟩ : Buffer) ∈
      scratch C := by
  have hb : b ∈ ownRaw.buffers := List.mem_of_find?_eq_some h
  have hx : b.name = x := by simpa using List.find?_some h
  simp only [scratch, List.mem_append, List.mem_filter]
  left
  refine ⟨?_, by show (!(keptNames.map (rp ++ ·)).contains (rp ++ x)) = true; rw [hk]; rfl⟩
  simp only [ownBufs, List.mem_map]
  exact ⟨b, hb, by rw [hx]⟩

theorem ans_clr2 : "r.ans" ∈ (clr2 C).map (·.name) :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨raw_mem_scratch C raw_ans (by rfl), by rfl⟩, rfl⟩

theorem al_clr2 : "r.al" ∈ (clr2 C).map (·.name) :=
  List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨raw_mem_scratch C raw_al (by rfl), by rfl⟩, rfl⟩

theorem l_clr2 : "r.l" ∈ (clr2 C).map (·.name) :=
  List.mem_map.mpr ⟨cbuf "r.l" 1 C.W, List.mem_filter.mpr
    ⟨by simp [scratch], by rfl⟩, rfl⟩

/-- **`clear2`** zeroes the answer buffers. -/
theorem run_clear2 (env : String → ℕ) (s : Store) (F : String → List ℕ)
    (hans : (F "r.ans").length = C.Lans) (hal : (F "r.al").length = 1) (hl : (F "r.l").length = 1)
    (hZ : F "r.Z" = List.replicate (Zlen C) 0) :
    Node.run (rcircuit C A kA a) kA HB (clear2 C) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (fun x => if x ∈ (clr2 C).map (·.name) then List.replicate (ownL C x) 0 else F x) ++
        s.prefixed ap) := by
  have := run_clears C A kA a env s (clr2 C) F (fun b hb => by
    have hb' : b ∈ scratch C := (List.mem_filter.mp hb).1
    have ho := mem_ownBuffers_of_scratch C hb'
    obtain ⟨⟨l, hl'⟩, -⟩ := own_const C b ho
    refine ⟨List.mem_map_of_mem ho, ?_, ?_, ?_, Z_not_scratch C b hb'⟩
    · rw [ownL_of_mem C ho, hl']; rfl
    · rw [ownL_of_mem C ho]; exact le_Zlen C hb'
    · rcases mem_clr2 C (List.mem_map_of_mem hb) with h | h | h <;> rw [h]
      · rw [hans, ownL_ans]
      · rw [hal, ownL_al]
      · rw [hl, ownL_l]) hZ
  exact this

theorem fE_anst (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.ans" = List.replicate (ownL C "r.ans") 0 := by simp [fE, ownVal]
theorem fE_alt (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.al" = List.replicate (ownL C "r.al") 0 := by simp [fE, ownVal]
theorem fE_lt (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.l" = List.replicate (ownL C "r.l") 0 := by simp [fE, ownVal]
theorem fE_Zt (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.Z" = List.replicate (Zlen C) 0 := by
  rw [← ownL_Z C]; simp [fE, ownVal]

theorem ans_length_le {ans : List Bool} {xs : List ℕ} (h : (natsToBits xs).take ans.length = ans) :
    ans.length ≤ xs.length := by
  have := congrArg List.length h
  simp only [List.length_take, natsToBits, List.length_map] at this
  omega

/-- **The end of an answer.** -/
theorem run_ansTail (inst : Bridge.CInst C.D) (il : ℕ) (ans : List Bool) (st' : St C.κ)
    (F : String → List ℕ) (s : Store) (env : String → ℕ) (outs : List (Ref × Size))
    (hP : Post C inst il ans st' F) (hw : WideEnough C) :
    (Node.run (rcircuit C A kA a) kA HB (writeAnswer C (pre A outs) (fr "r.ans") C.Lans (fr "r.al"))
        env (Eg C F ++ s.prefixed ap) >>= fun s4 =>
      Node.run (rcircuit C A kA a) kA HB (clear2 C) env s4) =
      WR A kA env outs s ans >>= fun s' => pure (encS C inst il st' s') := by
  obtain ⟨hF, hal, hlen, hbits, hans⟩ := hP
  have hle : ans.length ≤ C.Lans := hlen ▸ ans_length_le hans
  have hlt : ans.length < 2 ^ C.W := by unfold WideEnough at hw; omega
  rw [Nat.mod_eq_of_lt hlt] at hal
  have hFl : F "r.l" = [0] := by
    rw [hF "r.l" (mem_l C) (by decide) (by decide), fE_lt, ownL_l]; rfl
  rw [run_writeAnswer C A kA a F s env outs ans.length ans hlen hbits hal hlt hans hlt
    (by rw [hFl]; rfl), bind_assoc]
  congr 1; funext s'
  rw [pure_bind, run_clear2 C A kA a env s' _ ?_ ?_ ?_ ?_, encS_eq]
  · congr 2
    apply Eg_congr
    intro b hb
    split_ifs with h
    · rcases mem_clr2 C h with rfl | rfl | rfl
      · rw [fE_anst]
      · rw [fE_alt]
      · rw [fE_lt]
    · have h1 : b ≠ "r.l" := fun e => h (e ▸ l_clr2 C)
      have h2 : b ≠ "r.ans" := fun e => h (e ▸ ans_clr2 C)
      have h3 : b ≠ "r.al" := fun e => h (e ▸ al_clr2 C)
      have : lUpd C A kA env F outs ans b = F b := by
        unfold lUpd; split
        · rfl
        · rw [Function.update_apply, if_neg h1]
      rw [this, hF b hb h2 h3]
  · unfold lUpd; split
    · exact hlen
    · rw [Function.update_apply, if_neg (by decide), hlen]
  · unfold lUpd; split
    · rw [hal]; rfl
    · rw [Function.update_apply, if_neg (by decide), hal]; rfl
  · unfold lUpd; split
    · rw [hFl]; rfl
    · rw [Function.update_apply, if_pos rfl]; rfl
  · unfold lUpd; split
    · rw [hF "r.Z" (mem_Z C) (by decide) (by decide), fE_Zt]
    · rw [Function.update_apply, if_neg (by decide), hF "r.Z" (mem_Z C) (by decide) (by decide),
        fE_Zt]

end AdvancedCryptography.ExpLUT.Red.Oracle

end
