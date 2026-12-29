import PE.ExpLUT.ReductionOracleSelMidBody

/-!
# The middle of `sel`: one lemma per node

`SRep F σ`: the own buffers of ring elements (`SB`) hold `σ`. `SOut n env F σ'`: the run of the
node `n` on `Eg C F ++ s.prefixed ap` is `pure` of a store of the same form whose buffers of ring
elements hold `σ'` and whose other buffers are unchanged. One lemma per Component (`so_*`), the chaining
of a sequence (`sx_out`) and a loop with an invariant (`sx_loop`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

theorem sm_HB_coins_zero' : (HB.coins 0 : NB (List Bool)) = pure [] := by
  apply OptionT.ext
  simp [HB, SigabaNeo.Circuit.Ops.coins_zero, ProbComp.eval_pure, OptionT.lift]

/-- Writing `n` ring elements into a list of ring elements. -/
theorem rlist_write {N K L o n : ℕ} (f g : ℕ → RR N K) (h : o + n ≤ L) :
    (rlist N K L f).take (o * N) ++ rlist N K n g ++
      (rlist N K L f).drop (o * N + (rlist N K n g).length) = rlist N K L (upd f o n g) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : rlist N K (o + n + d) f = (rlist N K o f ++ rlist N K n (fun r => f (o + r))) ++
      rlist N K d (fun r => f (o + n + r)) := by
    rw [rlist_add, rlist_add]
  have e2 : rlist N K (o + n + d) (upd f o n g) = (rlist N K o f ++ rlist N K n g) ++
      rlist N K d (fun r => f (o + n + r)) := by
    rw [rlist_add, rlist_add]
    congr 2
    · exact rlist_congr fun r hr => upd_lt hr
    · exact rlist_congr fun r hr => upd_mid hr
    · funext r; exact upd_ge (by omega)
  rw [e1, e2, length_rlistE]
  have hX := length_rlistE N K o f
  have hY := length_rlistE N K n (fun r => f (o + r))
  generalize rlist N K o f = X at hX ⊢
  generalize rlist N K n (fun r => f (o + r)) = Y at hY ⊢
  rw [List.append_assoc X Y, List.take_left' hX, ← List.append_assoc X Y,
    List.drop_left' (by rw [List.length_append, hX, hY])]

variable (C : Consts)

/-- **The buffers of ring elements hold `σ`.** -/
def SRep (F : String → List ℕ) (σ : SB → ℕ → Rg C.D) : Prop :=
  ∀ b : SB, F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) (σ b)

variable {C}

theorem srep_upd {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (h : SRep C F σ) (bo : SB)
    (f : ℕ → Rg C.D) :
    SRep C (Function.update F bo.name (rlist C.D.N C.D.K (bo.len C.D C.κ) f))
      (Function.update σ bo f) := by
  intro b
  by_cases hb : b = bo
  · subst hb; simp
  · rw [Function.update_of_ne (fun e => hb (SB.name_inj e)), Function.update_of_ne hb]
    exact h b

theorem srep_congr {F : String → List ℕ} {σ τ : SB → ℕ → Rg C.D} (h : SRep C F σ)
    (h' : ∀ b, ∀ r < b.len C.D C.κ, σ b r = τ b r) : SRep C F τ := by
  intro b; rw [h b, rlist_congr (h' b)]

theorem sb_len_F {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (h : SRep C F σ) (b : SB) :
    (F b.name).length = b.len C.D C.κ * C.D.N := by
  rw [h b, length_rlistE]

theorem rd_sb {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (h : SRep C F σ) (b : SB)
    {i o c : ℕ} (hi : i = o * C.D.N) (hb : o + c ≤ b.len C.D C.κ) :
    ((F b.name).drop i).take (c * C.D.N) = rlist C.D.N C.D.K c (fun r => σ b (o + r)) := by
  rw [h b, hi]; exact take_drop_rlist _ hb

theorem rd_le {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (h : SRep C F σ) (b : SB)
    {i o c : ℕ} (hi : i = o * C.D.N) (hb : o + c ≤ b.len C.D C.κ) :
    i + c * C.D.N ≤ (F b.name).length := by
  rw [sb_len_F h, hi, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hb

variable (C) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **The run of a node**: `pure` of a store whose buffers of ring elements hold `σ'`, the other
buffers unchanged. -/
def SOut (n : Node) (env : String → ℕ) (F : String → List ℕ) (σ' : SB → ℕ → Rg C.D) : Prop :=
  ∃ F', Node.run (rcircuit C A kA a) kA HB n env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ SRep C F' σ' ∧ ∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x

/-- A run of a list of nodes ending in a store with the property `Q`. -/
def SEx (ns : List Node) (env : String → ℕ) (F : String → List ℕ)
    (Q : (String → List ℕ) → Prop) : Prop :=
  ∃ F', Node.runAll (rcircuit C A kA a) kA HB ns env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ Q F'

variable {C A kA a s}

theorem sx_out {n : Node} {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {σ' : SB → ℕ → Rg C.D} {Q : (String → List ℕ) → Prop} (h : SOut C A kA a s n env F σ')
    (k : ∀ F', SRep C F' σ' → (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) →
      SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (n :: ns) env F Q := by
  obtain ⟨F', h1, h2, h3⟩ := h
  obtain ⟨F'', h4, h5⟩ := k F' h2 h3
  exact ⟨F'', by rw [Node.runAll_cons, h1, pure_bind, h4], h5⟩

theorem sx_nil {env : String → ℕ} {F : String → List ℕ} {Q : (String → List ℕ) → Prop}
    (h : Q F) : SEx C A kA a s [] env F Q :=
  ⟨F, by rw [Node.runAll_nil], h⟩

/-- A node given by its run and a store property, then the rest. -/
theorem sx_node {n : Node} {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {Q : (String → List ℕ) → Prop} {I : (String → List ℕ) → Prop}
    (h : ∃ F', Node.run (rcircuit C A kA a) kA HB n env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ I F')
    (k : ∀ F', I F' → SEx C A kA a s ns env F' Q) : SEx C A kA a s (n :: ns) env F Q := by
  obtain ⟨F', h1, h2⟩ := h
  obtain ⟨F'', h4, h5⟩ := k F' h2
  exact ⟨F'', by rw [Node.runAll_cons, h1, pure_bind, h4], h5⟩

/-- **A loop** with an invariant. -/
theorem sx_loop {i : String} {sz : Size} {body : Node} {env : String → ℕ}
    {I : ℕ → (String → List ℕ) → Prop} {F : String → List ℕ} (h0 : I 0 F)
    (hstep : ∀ k < sz.eval kA env, ∀ F, I k F →
      ∃ F', Node.run (rcircuit C A kA a) kA HB body (bindVar env i k) (Eg C F ++ s.prefixed ap) =
        pure (Eg C F' ++ s.prefixed ap) ∧ I (k + 1) F') :
    ∃ F', Node.run (rcircuit C A kA a) kA HB (.loop i sz body) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ I (sz.eval kA env) F' := by
  rw [Node.run_loop]
  generalize sz.eval kA env = n at hstep ⊢
  induction n with
  | zero => exact ⟨F, by simp, h0⟩
  | succ n ih =>
    obtain ⟨F1, h1, i1⟩ := ih fun k hk => hstep k (by omega)
    obtain ⟨F2, h2, i2⟩ := hstep n (by omega) F1 i1
    refine ⟨F2, ?_, i2⟩
    rw [List.range_succ, List.foldlM_append, h1, pure_bind, List.foldlM_cons, h2, pure_bind,
      List.foldlM_nil]

/-- A sequence node. -/
theorem sx_seq {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {Q : (String → List ℕ) → Prop} (h : SEx C A kA a s ns env F Q) :
    ∃ F', Node.run (rcircuit C A kA a) kA HB (.seq ns) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ Q F' := by
  rw [Node.run_seq]; exact h

/-! ### Calls -/

/-- **A call with one output of ring elements** and no coins. -/
theorem s_call {op : Op} {ps : List Size} {ins : List Ref} {bo : SB} {io : Index} {oo n : ℕ}
    {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ)
    (hl1 : ins.length = op.component.inputs.length) (hout : op.component.outputs.length = 1)
    (hin : ∀ q ∈ op.component.inputs.zip ins, q.2.buf ∈ ownNames C ∧
      q.2.idx.eval kA env + q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) ≤
        (F q.2.buf).length)
    (hfit : ∀ q ∈ op.component.inputs.zip (rdIns kA env F op ps ins), ∀ x ∈ q.2,
      x < 2 ^ q.1.width.eval 0 (op.component.env (ps.map (·.eval kA env))))
    (hreq : op.component.require (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) = true)
    (hrand : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) cs =
      [rlist C.D.N C.D.K n g])
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.call op ps ins [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n g)) := by
  refine ⟨_, ?_, srep_upd hrep bo (upd (σ bo) oo n g), fun x hx => ?_⟩
  · rw [run_call_own C A kA a op ps ins _ env F s hl1 (by simpa using hout.symm) hin hfit hreq
      (fun cs => by
        rw [hmean cs]
        refine ⟨by simp, ?_⟩
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
        rintro w rfl
        refine ⟨mem_sb C bo, ?_, ?_⟩
        · show io.eval kA env + _ ≤ _
          rw [hio, length_rlistE, sb_len_F hrep, ← Nat.add_mul]
          exact Nat.mul_le_mul_right _ hbo
        · intro y hy; rw [ownW_sb]; exact rlist_D_lt C.D g y hy)]
    simp only [hmean, hrand, sm_HB_coins_zero', pure_bind]
    congr 2
    simp only [updAll, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      updR]
    rw [hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]
  · exact Function.update_of_ne (fun e => hx bo e.symm) _ _

/-- The reads of a call with two ring inputs. -/
theorem rd2 {op : Op} {ps : List Size} {b0 b1 : SB} {i0 i1 : Index} {p0 p1 : Port}
    {env : String → ℕ} {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ)
    {o0 o1 c0 c1 : ℕ} (hin : op.component.inputs = [p0, p1])
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hc1 : p1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c1 * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + c1 ≤ b1.len C.D C.κ) :
    rdIns kA env F op ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }] =
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r)), rlist C.D.N C.D.K c1 (fun r => σ b1 (o1 + r))] := by
  simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
  rw [hc0, hc1, rd_sb hrep b0 hi0 hb0, rd_sb hrep b1 hi1 hb1]

theorem rd1 {op : Op} {ps : List Size} {b0 : SB} {i0 : Index} {p0 : Port}
    {env : String → ℕ} {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ)
    {o0 c0 : ℕ} (hin : op.component.inputs = [p0])
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ) :
    rdIns kA env F op ps [{ buf := b0.name, idx := i0 }] =
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r))] := by
  simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
  rw [hc0, rd_sb hrep b0 hi0 hb0]

/-- **A call with two ring inputs and one ring output.** -/
theorem s_call2 {op : Op} {ps : List Size} {b0 b1 bo : SB} {i0 i1 io : Index} {p0 p1 : Port}
    {o0 o1 oo c0 c1 n : ℕ} {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ}
    {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ)
    (hin : op.component.inputs = [p0, p1]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hw0 : p0.width.eval 0 (op.component.env (ps.map (·.eval kA env))) = C.D.K)
    (hc1 : p1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c1 * C.D.N)
    (hw1 : p1.width.eval 0 (op.component.env (ps.map (·.eval kA env))) = C.D.K)
    (hreq : ∀ xs, op.component.require (ps.map (·.eval kA env)) xs = true)
    (hrand : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env))
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r)), rlist C.D.N C.D.K c1 (fun r => σ b1 (o1 + r))] cs =
        [rlist C.D.N C.D.K n g])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + c1 ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.call op ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
      [{ buf := bo.name, idx := io }]) env F (Function.update σ bo (upd (σ bo) oo n g)) := by
  have hrd := rd2 (kA := kA) (ps := ps) hrep hin hc0 hc1 hi0 hb0 hi1 hb1
  refine s_call hrep (by simp [hin]) hout ?_ ?_ (hreq _) hrand (fun cs => by rw [hrd]; exact hmean cs)
    hio hbo
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl)
    · exact ⟨mem_sb C b0, by rw [hc0]; exact rd_le hrep b0 hi0 hb0⟩
    · exact ⟨mem_sb C b1, by rw [hc1]; exact rd_le hrep b1 hi1 hb1⟩
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl) x hx
    · rw [hw0]; exact rlist_D_lt C.D _ x hx
    · rw [hw1]; exact rlist_D_lt C.D _ x hx

/-- **A call with one ring input and one ring output.** -/
theorem s_call1 {op : Op} {ps : List Size} {b0 bo : SB} {i0 io : Index} {p0 : Port}
    {o0 oo c0 n : ℕ} {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ}
    {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ)
    (hin : op.component.inputs = [p0]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hw0 : p0.width.eval 0 (op.component.env (ps.map (·.eval kA env))) = C.D.K)
    (hreq : ∀ xs, op.component.require (ps.map (·.eval kA env)) xs = true)
    (hrand : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env))
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r))] cs = [rlist C.D.N C.D.K n g])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.call op ps [{ buf := b0.name, idx := i0 }]
      [{ buf := bo.name, idx := io }]) env F (Function.update σ bo (upd (σ bo) oo n g)) := by
  have hrd := rd1 (kA := kA) (ps := ps) hrep hin hc0 hi0 hb0
  refine s_call hrep (by simp [hin]) hout ?_ ?_ (hreq _) hrand (fun cs => by rw [hrd]; exact hmean cs)
    hio hbo
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q rfl
    exact ⟨mem_sb C b0, by rw [hc0]; exact rd_le hrep b0 hi0 hb0⟩
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q rfl x hx
    rw [hw0]; exact rlist_D_lt C.D _ x hx

/-- **A copy between ring buffers.** -/
theorem so_copy {b0 bo : SB} {i0 io : Index} {c : Size} {o0 oo n : ℕ} {env : String → ℕ}
    {F : String → List ℕ} {σ : SB → ℕ → Rg C.D} (hrep : SRep C F σ)
    (hc : c.eval kA env = n * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.copy { buf := bo.name, idx := io } { buf := b0.name, idx := i0 } c) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => σ b0 (o0 + r))) := by
  have hrd : ((F b0.name).drop (i0.eval kA env)).take (c.eval kA env) =
      rlist C.D.N C.D.K n (fun r => σ b0 (o0 + r)) := by
    rw [hc]; exact rd_sb hrep b0 hi0 hb0
  refine ⟨_, ?_, srep_upd hrep bo (upd (σ bo) oo n fun r => σ b0 (o0 + r)), fun x hx =>
    Function.update_of_ne (fun e => hx bo e.symm) _ _⟩
  rw [run_copy_own C A kA a _ _ c env F s (mem_sb C b0) (by rw [hc]; exact rd_le hrep b0 hi0 hb0)
    (mem_sb C bo) (by rw [hc]; exact rd_le hrep bo hio hbo)
    (by rw [hrd, ownW_sb]; exact rlist_D_lt C.D _)]
  congr 2
  simp only [updR]
  rw [hrd, hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]

/-! ### The Components -/

/-- The product `X Yᵀ` of `MatMulT⟨m, n, p⟩`. -/
def mmF (D : Dims) (n p : ℕ) (f0 f1 : ℕ → Rg D) : ℕ → Rg D :=
  fun r => ∑ c ∈ Finset.range n, f0 (r / p * n + c) * f1 (r % p * n + c)

/-- The monomial of `MonoMul`. -/
def monoF (D : Dims) (Sw v : ℕ) : ℕ → Rg D := fun _ => monoX D.N ^ (Sw * v)

theorem meaning_MatMulT (D : Dims) (cs : List Bool) (m n p : ℕ) (f0 f1 : ℕ → Rg D) :
    MatMulT.meaning [m, n, p, D.N, D.K] [rlist D.N D.K (m * n) f0, rlist D.N D.K (p * n) f1] cs =
      [rlist D.N D.K (m * p) (mmF D n p f0 f1)] := by
  show [rlist D.N D.K (m * p) fun r => ∑ c ∈ Finset.range n,
    relems D.N D.K (rlist D.N D.K (m * n) f0) (r / p * n + c) *
      relems D.N D.K (rlist D.N D.K (p * n) f1) (r % p * n + c)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun r hr => Finset.sum_congr rfl fun c hc => ?_)
  have hc' := Finset.mem_range.mp hc
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hr
  have h1 : r / p < m := (Nat.div_lt_iff_lt_mul hp).mpr hr
  have h2 : r % p < p := Nat.mod_lt _ hp
  have e1 : r / p * n + c < m * n := by
    have : (r / p + 1) * n ≤ m * n := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this; omega
  have e2 : r % p * n + c < p * n := by
    have : (r % p + 1) * n ≤ p * n := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this; omega
  rw [relems_rlist D f0 e1, relems_rlist D f1 e2]

theorem meaning_MonoMul (D : Dims) (Sw v : ℕ) (cs : List Bool) :
    MonoMul.meaning [D.N, D.K, 8, Sw] [[v]] cs = [rlist D.N D.K 1 (monoF D Sw v)] :=
  congrArg (fun l => [l]) (rlist_one D.N D.K _)

variable {env : String → ℕ} {ps : List Size} {b0 b1 bo : SB} {i0 i1 io : Index}
  {o0 o1 oo : ℕ} {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}

theorem so_RAdd {n : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    SOut C A kA a s (.call ⟨RAdd, RAdd.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r + f1 r)) :=
  s_call2 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RAdd C.D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem so_RSub {n : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    SOut C A kA a s (.call ⟨RSub, RSub.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r - f1 r)) :=
  s_call2 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RSub C.D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem so_ScaleG {mm : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [mm, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + mm ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + 2 ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + mm * (2 * C.D.K) ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < mm, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < 2, σ b1 (o1 + r) = f1 r) :
    SOut C A kA a s (.call ⟨ScaleG, ScaleG.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (mm * (2 * C.D.K)) fun q =>
        f0 (q / (2 * C.D.K)) * f1 (q % (2 * C.D.K) / C.D.K) * gad C.D.N C.D.K (q % C.D.K))) :=
  s_call2 (c0 := mm) (c1 := 2) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_ScaleG C.D cs mm f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem so_MatMulT {mm n p : ℕ} (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [mm, n, p, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + mm * n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + p * n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + mm * p ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.call ⟨MatMulT, MatMulT.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (mm * p)
        (mmF C.D n p (fun r => σ b0 (o0 + r)) (fun r => σ b1 (o1 + r))))) := by
  refine s_call2 (c0 := mm * n) (c1 := p * n) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl) ?_
    hi0 hb0 hi1 hb1 hio hbo
  intro cs
  rw [hps]
  exact meaning_MatMulT C.D cs mm n p _ _

theorem so_Aut {n W j neg : ℕ} (f0 : ℕ → Rg C.D) (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K, W, j, neg])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) :
    SOut C A kA a s (.call ⟨Aut, Aut.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => sigmaE C.D.N C.D.K W (expOf W j neg) (f0 r))) :=
  s_call1 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_Aut C.D cs n W j neg f0)
    hi0 hb0 hio hbo

theorem so_GInvT {n : ℕ} (f0 : ℕ → Rg C.D) (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + 2 * n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n * (2 * C.D.K) ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < 2 * n, σ b0 (o0 + r) = f0 r) :
    SOut C A kA a s (.call ⟨GInvT, GInvT.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (n * (2 * C.D.K)) fun q =>
        binaryDigit (f0 (q % (2 * C.D.K) / C.D.K * n + q / (2 * C.D.K))) (q % C.D.K))) :=
  s_call1 (c0 := 2 * n) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_GInvT C.D cs n f0)
    hi0 hb0 hio hbo

/-- `MonoMul` reading one byte of `r.xb2`. -/
theorem so_MonoMul {Sw v : ℕ} (hrep : SRep C F σ)
    (hps : ps.map (·.eval kA env) = [C.D.N, C.D.K, 8, Sw])
    (hx : ((F "r.xb2").drop (i0.eval kA env)).take 1 = [v]) (hv : v < 256)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + 1 ≤ bo.len C.D C.κ) :
    SOut C A kA a s (.call ⟨MonoMul, MonoMul.tm⟩ ps [{ buf := "r.xb2", idx := i0 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo 1 (monoF C.D Sw v))) := by
  have hin : MonoMul.inputs = [pt "x" 1 "E"] := rfl
  have hm : ∀ cs, MonoMul.meaning [C.D.N, C.D.K, 8, Sw] [[v]] cs =
      [rlist C.D.N C.D.K 1 (monoF C.D Sw v)] := fun cs => meaning_MonoMul C.D Sw v cs
  have hrd : rdIns kA env F ⟨MonoMul, MonoMul.tm⟩ ps [{ buf := "r.xb2", idx := i0 }] = [[v]] := by
    simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    exact congrArg (fun l => [l]) hx
  refine s_call hrep rfl rfl ?_ ?_ rfl (by rw [hps]; rfl) (fun cs => by
      rw [hrd, hps]; exact hm cs) hio hbo
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
    rintro q rfl
    refine ⟨mem_xb2 C, ?_⟩
    have : ((F "r.xb2").drop (i0.eval kA env)).take 1 ≠ [] := by rw [hx]; simp
    show i0.eval kA env + 1 ≤ (F "r.xb2").length
    by_contra hc
    exact this (List.take_eq_nil_iff.mpr (Or.inr (List.drop_eq_nil_of_le (by omega))))
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
    rintro q rfl x hx
    simp only [List.mem_singleton] at hx
    subst hx
    rw [hps]; exact hv

/-- **A sampler** writing ring elements. -/
theorem s_samp {op : Op} {n : ℕ} {g : List Bool → ℕ → Rg C.D} (hrep : SRep C F σ)
    (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : op.component.require (ps.map (·.eval kA env)) [] = true)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env)) [] cs = [rlist C.D.N C.D.K n (g cs)])
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    Node.run (rcircuit C A kA a) kA HB (.call op ps [] [{ buf := bo.name, idx := io }]) env
        (Eg C F ++ s.prefixed ap) =
      HB.coins (op.component.randAt (ps.map (·.eval kA env))) >>= fun cs =>
        pure (Eg C (Function.update F bo.name
          (rlist C.D.N C.D.K (bo.len C.D C.κ) (upd (σ bo) oo n (g cs)))) ++ s.prefixed ap) := by
  have hrd : rdIns kA env F op ps [] = [] := by simp [rdIns, hin]
  rw [run_call_own C A kA a op ps [] _ env F s (by simp [hin]) (by simpa using hout.symm)
    (by simp [hin]) (by simp [hin]) (by rw [hrd]; exact hreq)
    (fun cs => by
      rw [hrd, hmean cs]
      refine ⟨by simp, ?_⟩
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
      rintro w rfl
      refine ⟨mem_sb C bo, ?_, ?_⟩
      · show io.eval kA env + _ ≤ _
        rw [hio, length_rlistE, sb_len_F hrep, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ hbo
      · intro y hy; rw [ownW_sb]; exact rlist_D_lt C.D _ y hy)]
  simp only [hrd, hmean]
  congr 1; funext cs
  congr 2
  simp only [updAll, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, updR]
  rw [hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]

end AdvancedCryptography.ExpLUT.Red.Oracle

end
