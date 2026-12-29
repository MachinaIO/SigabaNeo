import PE.ExpLUT.ReductionOracleBase

/-!
# The replaced oracle nodes: the interface of the channels

The replacement `handle` of an oracle node of channel `i < 3` reads the query word into `r.q`,
`r.ql` (`qk`), runs the own algorithm of the channel and `clear1`, writes the answer and runs
`clear2`. This file states what each channel must do (`ChanOK`): the run of
`[ownNode C (chanAlg i), clear1 C]` from the encoding of a good state with the query word has the
law of the experiment's oracle `oracleR` on the query, every final store being the encoding of the
new state except for the answer buffers, which hold the answer word (`Post`). It also proves the
zeroing of the scratch buffers (`run_clears`, `run_clear1`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

@[simp] theorem sev0 (κ : ℕ) (env : String → ℕ) : Size.eval κ env 0 = 0 := rfl

variable (C : Consts)

/-! ### Zeroing scratch buffers -/

theorem mem_ownBuffers_of_scratch {b : Buffer} (hb : b ∈ scratch C) : b ∈ ownBuffers C := by
  simp only [scratch, List.mem_append, List.mem_filter, List.mem_singleton] at hb
  rcases hb with ⟨h, -⟩ | rfl
  · simp [ownBuffers, h]
  · simp [ownBuffers]

theorem ownL_of_mem {b : Buffer} (hb : b ∈ ownBuffers C) :
    ownL C b.name = b.length.eval 0 fun _ => 0 := by
  simp [ownL, find_own C b hb]

theorem le_foldl_max (l : List Buffer) (f : Buffer → ℕ) :
    ∀ (m0 : ℕ), m0 ≤ l.foldl (fun m b => max m (f b)) m0 ∧
      ∀ b ∈ l, f b ≤ l.foldl (fun m b => max m (f b)) m0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro m0
    obtain ⟨h1, h2⟩ := ih (max m0 (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_trans (le_max_right _ _) h1
    · exact h2 b hb

theorem le_Zlen {b : Buffer} (hb : b ∈ scratch C) : (b.length.eval 0 fun _ => 0) ≤ Zlen C :=
  (le_foldl_max (scratch C) (fun b => b.length.eval 0 fun _ => 0) 0).2 b hb

theorem ownW_Z : ownW C "r.Z" = 1 := by
  have h : cbuf "r.Z" (Zlen C) 1 ∈ ownBuffers C := by simp [ownBuffers]
  have h2 := find_own C _ h
  simp only [cbuf] at h2
  simp [ownW, h2, Size.eval]

theorem ownL_Z : ownL C "r.Z" = Zlen C := by
  have h : cbuf "r.Z" (Zlen C) 1 ∈ ownBuffers C := by simp [ownBuffers]
  have h2 := find_own C _ h
  simp only [cbuf] at h2
  simp [ownL, h2, Size.eval]

theorem Z_not_scratch : ∀ b ∈ scratch C, b.name ≠ "r.Z" := by
  intro b hb
  simp only [scratch, List.mem_append, List.mem_filter, List.mem_singleton] at hb
  rcases hb with ⟨h, -⟩ | rfl
  · simp only [ownBufs, List.mem_map] at h
    obtain ⟨x, hxm, rfl⟩ := h
    intro e
    have : x.name = "Z" := by
      have := congrArg String.toList e
      simp [rp, String.toList_append] at this
      exact String.ext this
    -- the own code has no buffer named `Z`
    exact absurd this (by
      intro hx
      have hmem : "Z" ∈ rawNames := by rw [← hx]; exact List.mem_map_of_mem hxm
      revert hmem; decide +kernel)
  · simp [cbuf]

/-- **Zeroing own buffers** from the zero buffer `r.Z`. -/
theorem run_clears (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store) :
    ∀ (bs : List Buffer) (F : String → List ℕ),
      (∀ b ∈ bs, b.name ∈ ownNames C ∧ b.length.eval kA env = ownL C b.name ∧
        ownL C b.name ≤ Zlen C ∧ (F b.name).length = ownL C b.name ∧ b.name ≠ "r.Z") →
      F "r.Z" = List.replicate (Zlen C) 0 →
      Node.run (rcircuit C A kA a) kA HB
          (.seq (bs.map fun b => .copy (fr b.name) (fr "r.Z") b.length)) env
          (Eg C F ++ s.prefixed ap) =
        pure (Eg C (fun x => if x ∈ bs.map (·.name) then List.replicate (ownL C x) 0 else F x) ++
          s.prefixed ap)
  | [], F, _, _ => by simp
  | b :: bs, F, h, hZ => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h b List.mem_cons_self
    simp only [List.map_cons, Node.run_seq, Node.runAll_cons]
    rw [run_copy_own C A kA a (fr b.name) (fr "r.Z") b.length env F s (mem_Z C)
      (by simp [fr, Index.eval, hZ, h2, h3]) h1 (by simp [fr, Index.eval, h2, h4])
      (by
        intro y hy
        simp only [hZ, fr, Index.eval, Size.eval, List.map_nil, List.sum_nil, add_zero,
          List.drop_zero] at hy
        rw [List.eq_of_mem_replicate (List.mem_of_mem_take hy)]
        exact Nat.two_pow_pos _), pure_bind]
    have hys : ((F (fr "r.Z").buf).drop ((fr "r.Z").idx.eval kA env)).take
        (b.length.eval kA env) = List.replicate (ownL C b.name) 0 := by
      simp only [fr, Index.eval, sev0, List.map_nil, List.sum_nil, add_zero, List.drop_zero, hZ, h2,
        List.take_replicate, min_eq_left h3]
    have hupd : updR kA env F (fr b.name) (List.replicate (ownL C b.name) 0) =
        Function.update F b.name (List.replicate (ownL C b.name) 0) := by
      simp only [updR, fr, Index.eval, sev0, List.map_nil, List.sum_nil, add_zero,
        List.take_zero, List.nil_append, List.length_replicate]
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    rw [hys, hupd]
    have := run_clears A kA a env s bs (Function.update F b.name (List.replicate (ownL C b.name) 0))
      (fun b' hb' => by
        obtain ⟨g1, g2, g3, g4, g5⟩ := h b' (List.mem_cons_of_mem _ hb')
        refine ⟨g1, g2, g3, ?_, g5⟩
        simp only [Function.update_apply]
        split
        · rename_i he; rw [he]; simp
        · exact g4)
      (by rw [Function.update_apply, if_neg (Ne.symm h5), hZ])
    simp only [Node.run_seq] at this
    rw [this]
    congr 3
    funext x
    simp only [List.map_cons, List.mem_cons, Function.update_apply]
    by_cases hx : x = b.name
    · subst hx; simp
    · by_cases hm : x ∈ bs.map (·.name) <;> simp [hx, hm]

/-- The scratch buffers that `clear1` zeroes. -/
def clr1 : List Buffer := (scratch C).filter fun b => !ansNames.contains b.name

/-- The contents after `clear1`. -/
def zero1 (F : String → List ℕ) (x : String) : List ℕ :=
  if x ∈ (clr1 C).map (·.name) then List.replicate (ownL C x) 0 else F x

/-- The scratch buffers have their lengths. -/
def ScratchLen (F : String → List ℕ) : Prop :=
  ∀ b ∈ scratch C, (F b.name).length = ownL C b.name

/-- **`clear1`** zeroes the scratch buffers other than the answer buffers. -/
theorem run_clear1 (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)
    (F : String → List ℕ) (hL : ScratchLen C F) (hZ : F "r.Z" = List.replicate (Zlen C) 0) :
    Node.run (rcircuit C A kA a) kA HB (clear1 C) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (zero1 C F) ++ s.prefixed ap) := by
  have := run_clears C A kA a env s (clr1 C) F (fun b hb => by
    have hb' : b ∈ scratch C := (List.mem_filter.mp hb).1
    have ho := mem_ownBuffers_of_scratch C hb'
    obtain ⟨⟨l, hl⟩, -⟩ := own_const C b ho
    refine ⟨List.mem_map_of_mem ho, ?_, ?_, hL b hb', Z_not_scratch C b hb'⟩
    · rw [ownL_of_mem C ho, hl]; rfl
    · rw [ownL_of_mem C ho]; exact le_Zlen C hb') hZ
  exact this

/-! ### The channels -/

/-- The final contents of the own buffers after the own algorithm of a channel and `clear1`:
the encoding of the new state `st'`, except for `r.ans` (bits, the first ones the answer `ans`)
and `r.al` (the length of the answer). -/
def Post (inst : Bridge.CInst C.D) (il : ℕ) (ans : List Bool) (st' : St C.κ)
    (F : String → List ℕ) : Prop :=
  (∀ b ∈ ownNames C, b ≠ "r.ans" → b ≠ "r.al" → F b = fE C inst il st' b) ∧
  F "r.al" = [ans.length % 2 ^ C.W] ∧ (F "r.ans").length = C.Lans ∧ (∀ x ∈ F "r.ans", x < 2) ∧
  (natsToBits (F "r.ans")).take ans.length = ans

/-- **What channel `i` does**: from the encoding of a good state with the query word `w` in `r.q`,
`r.ql`, the own algorithm of the channel and `clear1` have the law of the experiment's oracle on
`(i, w)`, every final store being an encoding `Post` of the new state with the answer. -/
def ChanOK (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (i : Fin 3) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (w : List Bool),
    1 ≤ C.κ → WideEnough C → Good C st → KeyLaw S hS keyW → w.length ≤ C.L →
    ∃ X : List Bool × St C.κ → PMF (Option Store),
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C (chanAlg i.val), clear1 C]) env
          (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run =
        (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).bind X ∧
      ∀ q ∈ (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).support,
        ∀ o ∈ (X q).support, ∃ F, o = some (Eg C F ++ s.prefixed ap) ∧ Post C inst il q.1 q.2 F

end AdvancedCryptography.ExpLUT.Red.Oracle

end
