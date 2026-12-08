import PE.RingBTVW.LayerRowKeys

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Lattices Matrix Family Fresh PE.BranchingProgram Cslib Cslib.Probability

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "cfg" => (config m (predicateBound S n))
local notation "ringS" => (ringAt m n)
local notation "k" => (digits m)
local notation "Coeff" => (Rg (degree m) (modulusBits m))
local notation "cols" => Fin (Conf.d cfg)
local notation "View" => MPK ringS cols (TrapCol k) × Ciphertext ringS cols (TrapCol k)
local notation "sample" => Matrix (Fin 1) (Col k) Coeff × Matrix (Fin 1) (Col k) Coeff
local instance : Nonempty cols := ⟨⟨0,Nat.two_pow_pos _⟩⟩
local instance : DecidableEq (ringS).ctBits.Index :=
  inferInstanceAs (DecidableEq (Fin 2 × Col k × Fin k × Fin (degree m)))

/-- Selection in the real third hybrid retains exactly the GSW and binary rows
needed by the simulated trapdoor, alongside the view supplied to the adversary. -/
noncomputable def selectThree (ab : sample) (x : Growing.Attribute n) :
    PMF (View × KeyWitness S t) :=
  (PMF.uniformOfFintype (Matrix (Fin 1) cols Coeff)).bind fun B₀ =>
    (Cslib.Probability.PMF.pi fun _ : JC ringS => PMF.uniformOfFintype (cols → Bool)).bind fun w =>
    (PMF.uniformOfFintype Coeff).bind fun p => (Encryption.rest (digit_capacity m) cfg n).bind fun rest =>
    (Encryption.flood (digit_capacity m) cfg n).bind fun e =>
      let r := coinsOf rest e
      let pk : MPK ringS cols (TrapCol k) :=
        ⟨B₀,toB₁ ringS ab,bjOf B₀ (inputBits x) r (hashCols B₀ w),p⟩
      let ct := { encrypt pk (inputBits x) false r with cj := floodCj B₀ w r }
      PMF.pure ((pk,ct),⟨x,scalar r.s * B₀ + r.e₀,r.Rm,wMat w,gswOf B₀ (inputBits x) r⟩)

theorem selectThree_view (ab : sample) (x : Growing.Attribute n) :
    (selectThree S t ab x).map Prod.fst = F3 (S := S) t x ab := by
  unfold selectThree F3 viewW
  simp only [PMF.map_bind,PMF.pure_map,PMF.pure_bind]

theorem selectThree_valid (ab : sample) (x : Growing.Attribute n) :
    ∀ s ∈ (selectThree S t ab x).support, s.2.attributeBits = x ∧ s.2.Valid s.1.1 := by
  intro s hs
  simp only [selectThree,PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at hs
  obtain ⟨B₀,_,w,_,p,_,rest,hr,e,_,rfl⟩ := hs
  refine ⟨rfl,fun _ => rfl,fun j => ?_,?_,fun _ _ _ => cnorm_bitVal_le _⟩
  · change bjOf B₀ (inputBits x) (coinsOf rest e) (hashCols B₀ w) j = _
    unfold bjOf
    rw [of_hashCols]
  · unfold Encryption.rest lawRestNF at hr
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at hr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,Rm,hRm,_,_,rfl⟩ := hr
    unfold lawRmBin at hRm
    rw [PMF.mem_support_map_iff] at hRm
    obtain ⟨bits,_,rfl⟩ := hRm
    exact fun _ _ _ => cnorm_bitVal_le _

/-- The ideal third hybrid keeps the private key-simulation coins but replaces
the base ciphertext by an independent uniform ciphertext. -/
noncomputable def selectIdeal (ab : sample) (x : Growing.Attribute n) :=
  (selectThree S t ab x).bind fun s =>
    (simulatorCiphertext (digit_capacity m) cfg n).map fun ct => ((s.1.1,ct),s.2)

theorem selectIdeal_view (ab : sample) (x : Growing.Attribute n) :
    (selectIdeal S t ab x).map Prod.fst = FI (S := S) t x ab := by
  unfold selectIdeal selectThree FI hybI1 contI
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind,PMF.bind_bind,PMF.pure_bind,PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun B₀ => ?_)
  rw [Cslib.Probability.PMF.pi_map,PMF.bind_map]
  unfold encryptionCoins lawCoins
  simp only [PMF.bind_bind,PMF.bind_map]
  rfl

theorem selectIdeal_valid (ab : sample) (x : Growing.Attribute n) :
    ∀ s ∈ (selectIdeal S t ab x).support, s.2.attributeBits = x ∧ s.2.Valid s.1.1 := by
  intro s hs
  simp only [selectIdeal,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hs
  obtain ⟨u,hu,ct,_,rfl⟩ := hs
  exact selectThree_valid S t ab x u hu

local notation "sample5" => Pub cols Coeff k × Pub cols Coeff k

/-- Deterministic public key, ciphertext and key witness obtained from hybrid five's
normal-form rows and four sampled fields. -/
noncomputable abbrev fiveOutput (inst : sample5) (x : Growing.Attribute n) (u₀ : Coeff)
    (w : JC ringS → cols → Bool) (Rm : Input n → Matrix cols (Col k) Coeff)
    (e : (ringS).Attr × (ringS).ctBits.Index → Matrix (Fin 1) (Col k) Coeff) :
    View × KeyWitness S t :=
  let B₀ := inst.1.1
  let a := inst.1.2.1
  let z := inst.1.2.2.1
  let p := inst.1.2.2.2
  let c₀ := scalar u₀ * B₀ + inst.2.1
  let c₁ : Matrix (Fin 1) (TrapCol k) Coeff := Matrix.of fun _ c => match c with
    | .inl _ => u₀
    | .inr (.inl c) => (scalar u₀ * a + inst.2.2.1) 0 c
    | .inr (.inr c) => (scalar u₀ * z + inst.2.2.2.1) 0 c
  let Ψ := fun j => gswPK B₀ c₀ * Rm j + bitR (R := Coeff) (inputBits x j) • (ringS).Γ.G
  let Bj := fun j => B₀ * wMat w j + bitsOf ringS Ψ j • (ringS).Γ₁.G
  ((⟨B₀,trapRowU a z,Bj,p⟩,⟨Ψ,c₀,c₁,fun j => c₀ * wMat w j + e j,u₀*p+inst.2.2.2.2+0⟩),
    ⟨x,c₀,Rm,wMat w,Ψ⟩)

/-- Selection from the normal-form sample uses its two rows in the public
ciphertext and keeps the binary matrices used to compute those rows' encodings. -/
noncomputable def selectFive (inst : sample5) (x : Growing.Attribute n) : PMF (View × KeyWitness S t) := do
  let u₀ ← PMF.uniformOfFintype Coeff
  let w ← Cslib.Probability.PMF.pi fun _ : JC ringS => PMF.uniformOfFintype (cols → Bool)
  let Rm ← lawRmBin (S := ringS) (Wd := cols)
  let e ← Encryption.flood (digit_capacity m) cfg n
  pure (fiveOutput S t inst x u₀ w Rm e)

theorem selectFive_view (inst : sample5) (x : Growing.Attribute n) :
    (selectFive S t inst x).map Prod.fst = F5 (S := S) t x inst := by
  unfold selectFive F5 reduction5
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind,PMF.pure_map,Bool.false_eq_true,ite_false]
  iterate 4 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  congr 5
  ext a b
  rcases b with b | b | b <;> rfl

theorem selectFive_valid (inst : sample5) (x : Growing.Attribute n) :
    ∀ s ∈ (selectFive S t inst x).support, s.2.attributeBits = x ∧ s.2.Valid s.1.1 := by
  intro s hs
  simp only [selectFive,Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at hs
  obtain ⟨_,_,_,_,Rm,hr,_,_,rfl⟩ := hs
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_,fun _ _ _ => cnorm_bitVal_le _⟩
  unfold lawRmBin at hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨bits,_,rfl⟩ := hr
  exact fun _ _ _ => cnorm_bitVal_le _

/-- The selection kernel after the registered instance parser. -/
noncomputable def selectRows (j : Step) (z : Rows S n j × Rows S n j) :
    Growing.Attribute n → PMF (View × KeyWitness S t) :=
  let e := RingBTVW.Prog.enumFin (Col k)
  let f := RingBTVW.Prog.enumFin (Idx5 cols k)
  match j,z with
  | .realThree,v => selectThree S t (split3 (v.1 ∘ e,v.2 ∘ e))
  | .realFive,v => selectFive S t (split5 (v.1 ∘ f,v.2 ∘ f))
  | .idealThree,v => selectIdeal S t (split3 (v.1 ∘ e,v.2 ∘ e))

attribute [local irreducible] selectThree selectFive selectIdeal KeyWitness.answer
  PE.Generic.oracle rowObservations jointGame

/-- The challenger presented to the adversary after the instance has been decoded. -/
noncomputable def selectedOracle (hS : 0 < S) (j : Step) (z : Rows S n j × Rows S n j) :
    PE.Generic.Spec (Growing.univ S hS n) (View × KeyWitness S t) :=
  let select := selectRows S t j z
  let joint := PE.Generic.jointViewSpec (U := Growing.univ S hS n) (linearUseParams n)
    (implementation S hS n) (publicCodec n (digit_capacity m) cfg).enc
    (publicKeyAnswer S t) (shiftedView S t) (fun x => (select x).map Prod.fst)
  { joint.comap Prod.fst select with key := fun s => KeyWitness.answer s.2 s.1.1 }

theorem selectRows_valid (j : Step) (z : Rows S n j × Rows S n j) :
    ∀ x, ∀ s ∈ (selectRows S t j z x).support, s.2.attributeBits = x ∧ s.2.Valid s.1.1 := by
  cases j
  · exact selectThree_valid S t _
  · exact selectFive_valid S t _
  · exact selectIdeal_valid S t _

theorem selectRows_project (hS : 0 < S) (A : Machine 3) (j : Step) (z : Rows S n j × Rows S n j) :
    jointGame hS t A (fun x => (selectRows S t j z x).map Prod.fst) = rowObservations hS t A j z := by
  cases j <;> unfold rowObservations
  · exact congrArg (jointGame hS t A) (funext (selectThree_view S t _))
  · exact congrArg (jointGame hS t A) (funext (selectFive_view S t _))
  · exact congrArg (jointGame hS t A) (funext (selectIdeal_view S t _))

/-- All three simulated-key challengers produce the guarded word required by the harness. -/
theorem selected_row_post (hS : 0 < S) (A : Machine 3) (j : Step) (z : Rows S n j × Rows S n j) :
    let U := Growing.univ S hS n
    ((A.runWith (PE.Generic.oracle (selectedOracle S t hS j z))
      (PE.paramsWord U (linearUseParams n)) {}).map PE.Generic.obs).map (PE.Generic.postG (U := U)) =
      (rowObservations hS t A j z).map (PE.Generic.postG (U := U)) := by
  intro U
  exact (simulated_joint_post hS A (selectRows S t j z) Prod.fst Prod.snd
    (selectRows_valid S t j z)).trans
      (congrArg (PMF.map (PE.Generic.postG (U := U))) (selectRows_project S t hS A j z))

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
