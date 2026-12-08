import PE.ExpLUT.Family.LayerReductionPublic

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape PE.TapeBanks AdvancedEncryption.ExpLUT.Prog
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo MVM

private abbrev bank (raw v : List Bool) :=
  banks (![raw,v,[]] : Store 3) (fun _ : Fin 247 => [])

private noncomputable def readField (D : Dims) (n : ℕ) {f : Raw D n → Rg D}
    (a : Field (wordEnc D n) (rEnc D) f) :=
  first 247 (Field.append a.offset (D.N*D.K))

private theorem readField_run (D : Dims) (n : ℕ) {f : Raw D n → Rg D}
    (a : Field (wordEnc D n) (rEnc D) f) (s : Raw D n) :
    let raw := (wordEnc D n).enc s
    (readField D n a).run (bank raw []) = bank raw ((rEnc D).enc (f s)) := by
  intro raw
  have h := Field.append_run a s []
  rw [List.nil_append] at h
  exact (first_run ..).trans (congrArg (fun v => banks v (fun _ : Fin 247 => [])) h)

/-- Pair the value of a circular sample with its independently sampled public row. -/
noncomputable def coreEntry (D : Dims) (n : ℕ) {f : Raw D n → Rg D}
    (c : Coord D) (a : Field (wordEnc D n) (rEnc D) f) (g : Rg D) :=
  (readField D n (instanceRing D n true c)).seq ((fieldPlus D n a).seq (addConstant D g))

set_option maxRecDepth 10000 in
theorem coreEntry_run (D : Dims) (n : ℕ) {f : Raw D n → Rg D}
    (c : Coord D) (a : Field (wordEnc D n) (rEnc D) f) (g : Rg D) (s : Raw D n) :
    let raw := (wordEnc D n).enc s
    (coreEntry D n c a g).run (bank raw []) =
      bank raw ((rEnc D).enc (coordV D s.2.1 c + f s + g)) := by
  intro raw
  have a₁ := readField_run D n (instanceRing D n true c) s
  have a₂ := fieldPlus_run D n a s (coordV D s.2.1 c) (fun _ => [])
  have a₃ := addConstant_run D g (coordV D s.2.1 c + f s) raw (fun _ => [])
  dsimp only [coreEntry,Tape.Prog.run_seq]
  exact ((congrArg (fun v => (addConstant D g).run ((fieldPlus D n a).run v)) a₁).trans
    (congrArg (fun v => (addConstant D g).run v) a₂)).trans a₃

theorem coreEntry_cert (D : Dims) (n : ℕ) {f : Raw D n → Rg D}
    (c : Coord D) (a : Field (wordEnc D n) (rEnc D) f) (g : Rg D) :
    Deterministic (coreEntry D n c a g) :=
  (Deterministic.left _ (field_cert ..)).seq ((fieldPlus_cert ..).seq (addConstant_cert ..))

/-- The initial and input columns use the ordinary hash. Each automorphism
column applies its selected automorphism to the same sum before adding noise. -/
private def hashCode : Option ℕ → Code
  | none => .op .add 4 0 1
  | some _ => .seq (.op .add 4 0 1) (.op .aut 4 4 5)

private noncomputable def hashRegs (D : Dims) (k : Option ℕ) : St :=
  fun r => if r = 5 then List.replicate (k.elim 0 (κD D)) false else []

private noncomputable def twist (D : Dims) (k : Option ℕ) (a : Rg D) : Rg D :=
  k.elim a (fun j => (setting D).E.σ ((setting D).kf j) a)

private theorem hash_result (D : Dims) (k : Option ℕ) (a b : Rg D) :
    MVM.exec D.N D.K (hashCode k)
      (Function.update (Function.update (hashRegs D k) 0 ((rEnc D).enc a)) 1 ((rEnc D).enc b)) 4 =
        (rEnc D).enc (twist D k (a+b)) := by
  cases k with
  | none => simp [hashCode,twist,rEnc_enc,MVM.canonW_add D.K_pos]
  | some j => simp [hashCode,hashRegs,twist,σ_kf,rEnc_enc,MVM.canonW_add D.K_pos,
      MVM.canonW_aut D.K_pos D.N_pos (κD_pos D j),MVM.exec_seq]

noncomputable def cipherHashEntry (D : Dims) (n : ℕ) (k : Option ℕ)
    (i : PrI (setting D) (Fin n)) {f : Raw D n → Rg D} (err : Field (wordEnc D n) (rEnc D) f) :=
  (combine D (hashSource D n .instanceValues i) (hashBlock D n 1 i) (hashRegs D k) (hashCode k)).seq
    (first 105 (fieldPlus D n err))

theorem cipherHashEntry_run (D : Dims) (n : ℕ) (k : Option ℕ)
    (i : PrI (setting D) (Fin n)) {f : Raw D n → Rg D}
    (err : Field (wordEnc D n) (rEnc D) f) (s : Raw D n) :
    let raw := (wordEnc D n).enc s
    let core := redCore s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    let v := (fun j => core.1 (.inl j)) ⬝ᵥ bv (s.2.2.2.2.2.2 i)
    (cipherHashEntry D n k i err).run (banks (bank raw []) (fun _ => [])) =
      banks (bank raw ((rEnc D).enc (twist D k v + f s))) (fun _ : Fin 105 => []) := by
  intro raw core v
  let h (row : HashSource) := ∑ j, sourceRow D n s row j * bitVal (s.2.2.2.2.2.2 i j)
  have val : v = h .instanceValues + h (.publicRow 1) := by
    change (∑ j, (s.2.1.vB (.inl j) + s.2.2.1 (.inl j)) * bitVal (s.2.2.2.2.2.2 i j)) = _
    simp only [add_mul,Finset.sum_add_distrib]
    rfl
  have sum := combine_run D raw ((rEnc D).enc (h .instanceValues)) ((rEnc D).enc (h (.publicRow 1)))
    _ _ (hashRegs D k) (hashCode k) (fun _ => []) (fun _ => [])
    (hashSource_run D n .instanceValues i s _) (hashSource_run D n (.publicRow 1) i s _)
  rw [hash_result,← val] at sum
  rw [cipherHashEntry,Tape.Prog.run_seq,sum,first_run]
  exact congrArg (fun x => banks x (fun _ : Fin 105 => [])) (fieldPlus_run D n err s _ _)

theorem cipherHashEntry_cert (D : Dims) (n : ℕ) (k : Option ℕ)
    (i : PrI (setting D) (Fin n)) {f : Raw D n → Rg D} (err : Field (wordEnc D n) (rEnc D) f) :
    Deterministic (cipherHashEntry D n k i err) :=
  (combine_cert _ _ _ _ _ (hashSource_cert ..) (hashSource_cert ..) (by cases k <;> trivial)).seq
    (Deterministic.left _ (fieldPlus_cert ..))

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
