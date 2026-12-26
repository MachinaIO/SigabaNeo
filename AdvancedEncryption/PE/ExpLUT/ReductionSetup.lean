import PE.ExpLUT.ReductionSetupHead

/-!
# The setup of the attribute-hiding reduction (`SetupGoal`)

`setupGoal_of`: when every instance word fits the reduction's input region
(`(Bridge.enc C.D inst).length ≤ C.Nx`), the setup (`init`, the constants, the input bits and
`fillInputs`) run from the reduction's initial store leaves the encoding of the initial state
followed by the adversary's initial store: `SetupGoal`.

The hypothesis is needed: `Bridge.enc` frames the coefficients with `Nat.bits`, so instance words
have different lengths, and a word longer than the input region is cut by `Program.wordIn`.
`Consts.Nx` must bound the length of every instance word for `SetupGoal` (and `RealizesC`) to hold.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Dim Arch
open SigabaNeo.Examples.Regev.Red (byName setAt put_byName put_append zeroStore zeroStore_lookup
  setAt_full zip_map_self lift_bind_congr)

namespace Stp

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-! ### The adversary's store -/

/-- The buffer `b` of `A` holds an array of its declared length. -/
def SizeOK (Z : Store) (b : String) : Prop :=
  ∃ arr, Z.lookup b = some arr ∧ arr.size = (lexp A b).eval kA (A.sizeEnv kA)

theorem sizeOK_put (Z : Store) (b b' : String) (v : Array ℕ) (hb : SizeOK A kA Z b)
    (hb' : SizeOK A kA Z b') (hv : v.size = (lexp A b).eval kA (A.sizeEnv kA)) :
    SizeOK A kA (Z.put b v) b' := by
  obtain ⟨arr, h1, -⟩ := hb
  obtain ⟨arr', h1', h2'⟩ := hb'
  by_cases e : b' = b
  · subst e; exact ⟨v, by simp [Store.lookup_put, h1], hv⟩
  · exact ⟨arr', by simp only [Store.lookup_put, e, ite_false, h1'], h2'⟩

theorem fit_get (b : String) (x : Array ℕ)
    (h : (match A.buffer? b with
      | some buf => x.size == buf.length.eval kA (A.sizeEnv kA) &&
          x.toList.all (· < 2 ^ buf.width.eval kA (A.sizeEnv kA))
      | none => false) = true) :
    ∃ bA, A.buffer? b = some bA ∧ x.size = bA.length.eval kA (A.sizeEnv kA) ∧
      ∀ y ∈ x.toList, y < 2 ^ bA.width.eval kA (A.sizeEnv kA) := by
  cases hb : A.buffer? b with
  | none => rw [hb] at h; cases h
  | some bA =>
    rw [hb] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨bA, rfl, h.1, h.2⟩

theorem lexp_of (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    lexp A b = bA.length := by simp [lexp, h]

theorem wexp_of (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    wexp A b = bA.width := by simp [wexp, h]

theorem sizeOK_zero (b : String) (bA : Buffer) (h : A.buffer? b = some bA) :
    SizeOK A kA (zeroStore A kA) b :=
  ⟨_, by rw [zeroStore_lookup, h]; rfl, by simp [lexp_of A b bA h]⟩

/-- The value `LenRegion` writes into `b`. -/
def lenVal (il : ℕ) (b : String) : List ℕ :=
  (List.range ((lexp A b).eval kA (A.sizeEnv kA))).map fun k =>
    if k = 0 then il % 2 ^ (wexp A b).eval kA (A.sizeEnv kA) else 0

theorem shapes_cons (b : String) (bs : List String) :
    Program.shapes A kA (b :: bs) =
      ((lexp A b).eval kA (A.sizeEnv kA), (wexp A b).eval kA (A.sizeEnv kA)) ::
        Program.shapes A kA bs := rfl

theorem shapes_eq' (bs : List String) :
    Program.shapes A kA bs =
      bs.map fun b => ((lexp A b).eval kA (A.sizeEnv kA), (wexp A b).eval kA (A.sizeEnv kA)) := rfl

/-! ### `PortWrite` and `LenRegion` into the adversary's regions -/

section Pre

variable (f : String → Array ℕ) (Z : Store) (env : String → ℕ)

theorem run_fill_pre (b : String) (L W : ℕ) (ao : Array ℕ) (bA : Buffer)
    (hszy : L ≤ (f "r.in").size) (hyb : ∀ x ∈ (f "r.in").toList.take L, x < 2 ^ 1)
    (hszk : 1 ≤ (f "r.inl").size) (hkb : ∀ x ∈ (f "r.inl").toList.take 1, x < 2 ^ W)
    (hlo : Z.lookup b = some ao) (hbA : A.buffer? b = some bA)
    (hszo : (lexp A b).eval kA env ≤ ao.size)
    (hwo : ∀ x ∈ SigabaNeo.Examples.Regev.chunks ((lexp A b).eval kA env) ((wexp A b).eval kA env)
      ((SigabaNeo.Examples.Regev.natsToBits (SigabaNeo.Examples.Regev.fit L
        ((f "r.in").toList.take L))).take (((f "r.inl").toList.take 1).headD 0)),
      x < 2 ^ bA.width.eval kA env) :
    Node.run (rgraph C A kA a) kA HB (.call oPW [lexp A b, wexp A b, cs L, cs W]
        [fr "r.in", fr "r.inl"] [fr (ap ++ b), fr "r.il"]) env (own C f Z) =
      (writeRef (rgraph C A kA a) kA (own C f (Z.put b (setAt ao 0 (SigabaNeo.Examples.Regev.chunks ((lexp A b).eval kA env)
        ((wexp A b).eval kA env)
        ((SigabaNeo.Examples.Regev.natsToBits (SigabaNeo.Examples.Regev.fit L
          ((f "r.in").toList.take L))).take (((f "r.inl").toList.take 1).headD 0)))))) env (fr "r.il")
        [min (min (((f "r.inl").toList.take 1).headD 0) L)
          ((lexp A b).eval kA env * (wexp A b).eval kA env) % 2 ^ W] : NB Store) := by
  have e0 : ∀ r : String, (fr r).idx.eval kA env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have ecs : ∀ n, (cs n).eval kA env = n := fun _ => rfl
  have := SigabaNeo.Examples.Regev.Red.run_fill (rgraph C A kA a) kA (own C f Z) env (lexp A b)
    (wexp A b) (cs L) (cs W) (fr "r.in") (fr "r.inl") (fr (ap ++ b)) (fr "r.il") (f "r.in") (f "r.inl") ao
    (bA.prefixed ap)
    (lookup_own C f Z _ (by decide)) (by rw [e0]; simpa [ecs] using hszy)
    (by rw [e0]; simpa [ecs] using hyb) (lookup_own C f Z _ (by decide))
    (by rw [e0]; simpa [ecs] using hszk) (by rw [e0]; simpa [ecs] using hkb)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, lookup_own_pre]; exact hlo)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, buffer?_rgraph_pre, hbA]; rfl)
    (by rw [e0]; simpa [ecs] using hszo)
    (by simp only [e0, ecs, List.drop_zero]; exact hwo)
  rw [HB_eq, oPW_eq, this]
  simp only [e0, ecs, List.drop_zero, show (fr (ap ++ b)).buf = ap ++ b from rfl, put_own_pre]

theorem run_len_pre (b : String) (W : ℕ) (ao : Array ℕ) (bA : Buffer)
    (hszk : 1 ≤ (f "r.il").size) (hkb : ∀ x ∈ (f "r.il").toList.take 1, x < 2 ^ W)
    (hlo : Z.lookup b = some ao) (hbA : A.buffer? b = some bA)
    (hszo : (lexp A b).eval kA env ≤ ao.size)
    (hwo : ∀ x ∈ (List.range ((lexp A b).eval kA env)).map (fun i => if i = 0 then
      ((f "r.il").toList.take 1).headD 0 % 2 ^ (wexp A b).eval kA env else 0),
      x < 2 ^ bA.width.eval kA env) :
    Node.run (rgraph C A kA a) kA HB (.call oLR [lexp A b, wexp A b, cs W]
        [fr "r.il"] [fr (ap ++ b)]) env (own C f Z) =
      pure (own C f (Z.put b (setAt ao 0 ((List.range ((lexp A b).eval kA env)).map (fun i =>
        if i = 0 then ((f "r.il").toList.take 1).headD 0 % 2 ^ (wexp A b).eval kA env
        else 0))))) := by
  have e0 : ∀ r : String, (fr r).idx.eval kA env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have ecs : ∀ n, (cs n).eval kA env = n := fun _ => rfl
  have := SigabaNeo.Examples.Regev.Red.run_len (rgraph C A kA a) kA (own C f Z) env (lexp A b)
    (wexp A b) (cs W) (fr "r.il") (fr (ap ++ b)) (f "r.il") ao (bA.prefixed ap)
    (lookup_own C f Z _ (by decide)) (by rw [e0]; simpa [ecs] using hszk)
    (by rw [e0]; simpa [ecs] using hkb)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, lookup_own_pre]; exact hlo)
    (by rw [show (fr (ap ++ b)).buf = ap ++ b from rfl, buffer?_rgraph_pre, hbA]; rfl)
    (by rw [e0]; simpa [ecs] using hszo)
    (by simp only [e0, ecs, List.drop_zero]; exact hwo)
  rw [HB_eq, oLR_eq, this]
  simp only [e0, ecs, List.drop_zero, show (fr (ap ++ b)).buf = ap ++ b from rfl, put_own_pre]

end Pre

theorem run_lens (f : String → Array ℕ) (il : ℕ) (hil : f "r.il" = #[il]) (hilW : il < 2 ^ C.W)
    (bs : List String)
    (hfit : ∀ b ∈ bs, ∃ bA, A.buffer? b = some bA ∧
      ∀ y ∈ lenVal A kA il b, y < 2 ^ bA.width.eval kA (A.sizeEnv kA)) :
    ∀ Z : Store, (∀ b ∈ bs, SizeOK A kA Z b) →
    Node.runAll (rgraph C A kA a) kA HB
        (bs.map fun b => .call oLR [lexp A b, wexp A b, cs C.W] [fr "r.il"] [fr (ap ++ b)])
        (A.sizeEnv kA) (own C f Z) =
      pure (own C f (bs.foldl (fun s b => s.put b (lenVal A kA il b).toArray) Z)) := by
  induction bs with
  | nil => intro Z _; simp
  | cons b bs ih =>
    intro Z hZ
    obtain ⟨bA, hbA, hw⟩ := hfit b (List.mem_cons_self ..)
    obtain ⟨ao, hao, hsz⟩ := hZ b (List.mem_cons_self ..)
    have hv : (lenVal A kA il b).length = ao.size := by simp [lenVal, hsz]
    have e1 : ((f "r.il").toList.take 1).headD 0 = il := by simp [hil]
    rw [List.map_cons, Node.runAll_cons,
      run_len_pre C A kA a f Z (A.sizeEnv kA) b C.W ao bA (by simp [hil])
        (by simp [hil]; exact hilW) hao hbA (by omega) (by rw [e1]; exact hw)]
    rw [e1, show (List.range ((lexp A b).eval kA (A.sizeEnv kA))).map (fun i =>
        if i = 0 then il % 2 ^ (wexp A b).eval kA (A.sizeEnv kA) else 0) = lenVal A kA il b
        from rfl, setAt_full _ _ hv, pure_bind, List.foldl_cons]
    refine ih (fun b' hb' => hfit b' (List.mem_cons_of_mem _ hb')) _ fun b' hb' => ?_
    exact sizeOK_put A kA Z b b' _ (hZ b (List.mem_cons_self ..))
      (hZ b' (List.mem_cons_of_mem _ hb')) (by simp [lenVal])

/-! ### The own buffers of the encoding -/

theorem fE_il (inst : Bridge.CInst C.D) (il : ℕ) :
    Function.update (fE C inst 0) "r.il" #[il] = fE C inst il := by
  funext x
  by_cases h : x = "r.il"
  · subst h; simp [fE, ownVal]
  · rw [Function.update_of_ne h]
    simp only [fE, ownVal, h, ite_false]

theorem fE_r_il (inst : Bridge.CInst C.D) (il : ℕ) : fE C inst il "r.il" = #[il] := by
  simp [fE, ownVal]

theorem fE_r_in (inst : Bridge.CInst C.D) (il : ℕ) :
    fE C inst il "r.in" = (bitsToNats C.inp).toArray := by
  simp [fE, ownVal]

theorem fE_r_inl (inst : Bridge.CInst C.D) (il : ℕ) : fE C inst il "r.inl" = #[C.inpLen] := by
  simp [fE, ownVal]

theorem run_fillInputs (inst : Bridge.CInst C.D) (hW : WideEnough C) (ins : List String)
    (hfit : A.inputsFit kA ins
      ((Program.wordIn (Program.shapes A kA ins) C.inp).map List.toArray) = true) :
    Node.runAll (rgraph C A kA a) kA HB (fillInputs C A ins)
        (A.sizeEnv kA) (own C (fE C inst 0) (zeroStore A kA)) =
      pure (own C (fE C inst (ilOf C ins (Program.shapes A kA ins)))
        (A.initStore kA ins ((Program.wordIn (Program.shapes A kA ins) C.inp).map
          List.toArray))) := by
  have hW' := hW
  unfold WideEnough at hW'
  have hκW : C.inpLen < 2 ^ C.W := by omega
  cases ins with
  | nil => simp [fillInputs, ilOf, Program.shapes]; rfl
  | cons b0 bs =>
    set n0 := (lexp A b0).eval kA (A.sizeEnv kA) with hn0
    set w0 := (wexp A b0).eval kA (A.sizeEnv kA) with hw0
    set il := min C.inpLen (n0 * w0) with hil
    have hilW : il < 2 ^ C.W := lt_of_le_of_lt (Nat.min_le_left _ _) hκW
    simp only [Implementation.inputsFit, shapes_cons, Program.wordIn, List.map_cons,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hfit
    obtain ⟨hf0, hfs⟩ := hfit
    obtain ⟨bA0, hbA0, hsz0, hwid0⟩ := fit_get A kA b0 _ hf0
    rw [shapes_eq' A kA bs, List.map_map, List.map_map, zip_map_self, List.all_map,
      List.all_eq_true] at hfs
    have hfs' : ∀ b ∈ bs, ∃ bA, A.buffer? b = some bA ∧
        ∀ y ∈ lenVal A kA il b, y < 2 ^ bA.width.eval kA (A.sizeEnv kA) := by
      intro b hb
      obtain ⟨bA, hbA, -, hw⟩ := fit_get A kA b _ (hfs b hb)
      exact ⟨bA, hbA, fun y hy => hw y (by simpa [lenVal, Consts.inpLen, hil, hn0, hw0] using hy)⟩
    have hilOf : ilOf C (b0 :: bs) (Program.shapes A kA (b0 :: bs)) = il := by
      simp only [ilOf, shapes_cons, List.zip_cons_cons]; rfl
    rw [hilOf]
    simp only [fillInputs, shapes_cons, Node.runAll_cons]
    have hval : SigabaNeo.Examples.Regev.chunks ((lexp A b0).eval kA (A.sizeEnv kA))
        ((wexp A b0).eval kA (A.sizeEnv kA))
        ((SigabaNeo.Examples.Regev.natsToBits (SigabaNeo.Examples.Regev.fit C.inpLen
          ((fE C inst 0 "r.in").toList.take C.inpLen))).take
          (((fE C inst 0 "r.inl").toList.take 1).headD 0)) =
        SigabaNeo.Examples.Regev.chunks n0 w0 C.inp := by
      rw [fE_r_in, fE_r_inl]
      have hl : (bitsToNats C.inp).length = C.inpLen := by simp [bitsToNats, Consts.inpLen]
      simp only [List.toList_toArray, List.take_of_length_le (le_of_eq hl), List.take_succ_cons,
        List.take_zero, List.headD_cons]
      rw [show SigabaNeo.Examples.Regev.fit C.inpLen (bitsToNats C.inp) = bitsToNats C.inp by
        simp [SigabaNeo.Examples.Regev.fit, ← hl]]
      simp [SigabaNeo.Examples.Regev.natsToBits, bitsToNats, Function.comp_def, Consts.inpLen]
      rfl
    have hlen0 : (SigabaNeo.Examples.Regev.chunks n0 w0 C.inp).length =
        (Array.replicate (bA0.length.eval kA (A.sizeEnv kA)) 0).size := by
      simp [SigabaNeo.Examples.Regev.chunks, hn0, lexp_of A b0 bA0 hbA0]
    rw [run_fill_pre C A kA a (fE C inst 0) (zeroStore A kA) (A.sizeEnv kA) b0
      C.inpLen C.W (Array.replicate (bA0.length.eval kA (A.sizeEnv kA)) 0) bA0
      (by simp [fE_r_in, bitsToNats, Consts.inpLen])
      (by
        rw [fE_r_in]; intro x hx
        simp only [List.toList_toArray, bitsToNats] at hx
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
        cases c <;> decide)
      (by simp [fE_r_inl]) (by simp [fE_r_inl]; exact hκW)
      (by rw [zeroStore_lookup, hbA0]; rfl) hbA0 (by simp [lexp_of A b0 bA0 hbA0])
      (by rw [hval]; exact hwid0), hval, setAt_full _ _ hlen0, fE_r_inl,
      show ((#[C.inpLen].toList.take 1).headD 0) = C.inpLen from rfl,
      Nat.min_self, Nat.mod_eq_of_lt hilW,
      writeRef_own C A kA a (fE C inst 0) _ (A.sizeEnv kA) (fr "r.il") [il]
        (by decide) (by simp [fE_r_il, fr, Index.eval, Size.eval])
        (by simpa [fr_buf, wid_il] using hilW), pure_bind]
    rw [show (fr "r.il").buf = "r.il" from rfl, fE_r_il,
      show (fr "r.il").idx.eval kA (A.sizeEnv kA) = 0 by simp [fr, Index.eval, Size.eval],
      setAt_full _ _ (by simp), fE_il]
    rw [shapes_eq' A kA bs]
    have hsz0' : SizeOK A kA (zeroStore A kA) b0 := sizeOK_zero A kA b0 bA0 hbA0
    rw [run_lens C A kA a (fE C inst il) il (fE_r_il C inst il) hilW bs hfs' _ fun b hb => by
      obtain ⟨bA, hbA, -⟩ := hfs' b hb
      exact sizeOK_put A kA _ b0 b _ hsz0' (sizeOK_zero A kA b bA hbA)
        (by simp [SigabaNeo.Examples.Regev.chunks, hn0])]
    congr 2
    unfold Implementation.initStore
    simp only [Program.wordIn, List.map_cons, List.zip_cons_cons, List.foldl_cons, List.map_map,
      zip_map_self, List.foldl_map, Function.comp_def]
    rfl

/-! ### The initial store and the encoding -/

theorem E_eq (inst : Bridge.CInst C.D) (il : ℕ) :
    E C inst il {} = byName (ownBuffers C) (fE C inst il) := by
  unfold E byName
  refine List.map_congr_left fun b hb => ?_
  simp only [fE]
  split <;> rename_i h <;> simp only [h, ownLen_mem C b hb]

theorem initStore_rgraph (inst : Bridge.CInst C.D) :
    (rgraph C A kA a).initStore kA ["r.x", "r.xl"] (redInputs C inst) =
      own C (f0 C inst) (zeroStore A kA) := by
  have h1 : Fresh ap "r.x" := fresh_r "x"
  have h2 : Fresh ap "r.xl" := fresh_r "xl"
  have hz : (A.buffers.map (Buffer.prefixed ap)).map (fun b => (b.name,
      Array.replicate (b.length.eval kA ((rgraph C A kA a).sizeEnv kA)) 0)) =
      (zeroStore A kA).prefixed ap := by
    simp only [zeroStore, Store.prefixed, List.map_map]
    rfl
  have ho : (ownBuffers C).map (fun b => (b.name,
      Array.replicate (b.length.eval kA ((rgraph C A kA a).sizeEnv kA)) 0)) =
      byName (ownBuffers C) fun x => Array.replicate (ownLen C x) 0 := by
    unfold byName
    refine List.map_congr_left fun b hb => ?_
    show _ = (_, Array.replicate (ownLen C b.name) 0)
    rw [ownLen_mem C b hb, (own_const C b hb kA _).2]
  unfold Implementation.initStore
  rw [show (rgraph C A kA a).buffers = ownBuffers C ++ A.buffers.map (Buffer.prefixed ap)
    from rfl, List.map_append, hz, ho]
  simp only [redInputs, Program.wordIn, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, put_append, put_prefixed_fresh _ _ h1,
    put_prefixed_fresh _ _ h2, put_byName]
  congr 1

end Stp

open Stp in
/-- **Part 2, the setup**, when every instance word fits the input region. -/
theorem setupGoal_of (hNx : ∀ (C : Consts) (inst : Bridge.CInst C.D),
    (Bridge.enc C.D inst).length ≤ C.Nx) : SetupGoal := by
  intro C A kA a inst hW hfit
  have hW' := hW
  unfold WideEnough at hW'
  have hNxW : C.Nx < 2 ^ C.W := by omega
  have hin : C.inpLen < 2 ^ C.W := by omega
  have henv : (rgraph C A kA a).sizeEnv kA = A.sizeEnv kA := rfl
  rw [henv, initStore_rgraph, setup, Node.run_seq, Node.runAll_append,
    run_headH C A kA a (A.sizeEnv kA) (zeroStore A kA) inst (hNx C inst) hNxW, pure_bind,
    fH_eq C inst hin, run_fillInputs C A kA a inst hW a.inputs hfit, encS, E_eq]
  rfl

end AdvancedEncryption.ExpLUT.Red

end
