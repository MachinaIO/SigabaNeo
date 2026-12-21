import PE.ExpLUT.Practical.Reliability.KeyLaws

/-! Statistical distance of all four machine outputs for both authorized and unauthorized inputs. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness SpectralSampler AnchorTail

variable (H : Fits p) (C : Core p) (body : KeyBody p factors)
  (F : FinitePE.BP p) (x : Attr p) (b : Bool)

/-- The key law can change, but every other stage, including Dec for an
unauthorized predicate and the handling of malformed/empty inputs, remains
the specified finite algorithm. -/
def completeWords (a k : List Bool) : PMF Core.Transcript :=
  let w := wiring H F x b
  (C.enc.law (w.encInput a)).bind fun t =>
    PMF.pure (a,k,t,C.dec.eval (w.decInput a k t) [])

def issued (q : KeyLaw p) : Option (PK p × Trap p) → PMF (List Bool)
  | none => PMF.pure []
  | some (K,T) => (q F K T).map (keyCode H).put

def withKeys (q : KeyLaw p) : PMF Core.Transcript :=
  (setupLaw p).bind fun A =>
    (issued H F q A).bind (completeWords H C F x b ((masterCode H).put A))

theorem setup_identified :
    (protocol H body).setup.law (wiring H F x b).setupInput =
      (setupLaw p).map (masterCode H).put := by
  rw [Stage.law,setupLaw,PMF.map_comp]
  exact congrArg (PMF.map · (fair (setupBits p)))
    (funext fun w => stage_eval unitCode (masterCode H) (setupBits p)
      (fun _ => FinitePE.setup p factors) () w)

theorem key_identified (A : Option (PK p × Trap p)) :
    (protocol H body).keyGen.law ((wiring H F x b).keyInput ((masterCode H).put A)) =
      issued H F (rawLaw body) A := by
  rw [Stage.law]
  cases A with
  | none =>
    have he (u : List Bool) :
        (protocol H body).keyGen.eval ((wiring H F x b).keyInput []) u = [] := by
      apply short_stage
      change ([] ++ (bpCode p).code.enc F).length < (masterCode H).bits + (bpCode p).bits
      rw [List.nil_append, FixedEnc.length]
      exact Nat.lt_add_of_pos_left (master_pos H)
    change PMF.map ((protocol H body).keyGen.eval ((wiring H F x b).keyInput [])) _ = PMF.pure []
    rw [funext he]
    exact PMF.map_const _ _
  | some z =>
    obtain ⟨K,T⟩ := z
    rw [issued,rawLaw,PMF.map_comp]
    exact congrArg (PMF.map · (fair body.bits)) (funext (key_eval H body F x b K T))

theorem identified :
    (protocol H body).tmJoint (wiring H F x b) =
      withKeys H (protocol H body) F x b (rawLaw body) := by
  rw [Core.joint_run _ _ (Correctness.valid H body F x b),Core.joint,
    setup_identified,PMF.bind_map,withKeys]
  apply congrArg (PMF.bind (setupLaw p))
  funext A
  simp only [Function.comp_apply]
  rw [key_identified]
  rfl

/-- One shared setup and a single key issuance. The key comparison is
uniform in the public key but can use an admission event on the trapdoor. -/
theorem issuance (P : Profile p) (cap : ℝ) (ref : KeyLaw p) (δ : ℝ≥0∞)
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (h : ∀ K T, Source.Admitted P T cap → CloseTo (rawLaw body F K T) (ref F K T) δ) :
    CloseTo ((protocol H body).tmJoint (wiring H F x b))
      (withKeys H (protocol H body) F x b ref) (budget P cap + δ) := by
  rw [identified,withKeys,withKeys]
  refine setup_mix P cap ht hn ?_ ?_
  · rfl
  intro K T ha
  exact ((h K T ha).map (keyCode H).put).bind_left _

variable [NeZero p.q]

/-- The reference here retains finite extension sampling, whole-column
retry and the final key cutoff. Only the raw anchor samples change to
exact Gaussian coset draws. -/
def IdealKeys (P : Profile p) (ext : PMF (Option (Key p))) (r : Option ℕ) : KeyLaw p :=
  keyWith ext (match r with | none => reference P | some n => retryRows (reference P) n)

def Compared (P : Profile p) (ext : PMF (Option (Key p))) (r : Option ℕ) (d : ℝ) :=
  ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool),
    CloseTo (C.tmJoint (wiring H F x b))
      (withKeys H C F x b (IdealKeys P ext r)) (ENNReal.ofReal d)

structure Fees (P : Profile p) (D : Tables p) (s e a d : ℝ) : Prop where
  ht : p.sigmaT = trapdoorStdDev
  hn : p.mBar*p.tau*p.n ≤ 265*30*32768
  within : Within P D s e
  reliable : ∀ T, Source.Admitted P T s → Reliable T P D (1/72)
  event : budget P s ≤ ENNReal.ofReal a
  a0 : 0 ≤ a
  e0 : 0 ≤ e
  total : a + p.W * multiplier e ≤ d

variable {P : Profile p} {D : Tables p} {s e a d : ℝ}

theorem Fees.bound (h : Fees P D s e a d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ multiplier e) :
    budget P s + p.W * ENNReal.ofReal t ≤ ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact plus le_rfl h.event h.a0 (mul_nonneg (by positivity) ht)
    (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _))) h.total)

theorem Fees.original (h : Fees P D s e a d) :
    Compared H (protocol H (Correctness.original H P factors D)) P
      (extensionDraw p factors).law none d := by
  intro F x b
  refine (issuance H _ F x b P s _ (p.W * ENNReal.ofReal e) h.ht h.hn ?_).mono
    (h.bound h.e0 (by unfold multiplier; linarith [h.e0]))
  intro K T ha
  rw [original_exact]
  exact all_columns T (fun _ _ => h.within _ ha) _ F K

theorem Fees.indexed (h : Fees P D s e a d) (kind : Extension.Profile) (extra : ℕ) :
    Compared H (protocol H (Correctness.indexed H P D kind extra)) P
      (extLaw p kind extra) none d := by
  intro F x b
  refine (issuance H _ F x b P s _ (p.W * ENNReal.ofReal e) h.ht h.hn ?_).mono
    (h.bound h.e0 (by unfold multiplier; linarith [h.e0]))
  intro K T ha
  rw [indexed_exact]
  exact all_columns T (fun _ _ => h.within _ ha) _ F K

theorem Fees.retried (h : Fees P D s e a d) (kind : Extension.Profile) (r : ℕ) :
    Compared H (protocol H (Correctness.retried H P D kind r)) P
      (extLaw p kind 4) (some r) d := by
  intro F x b
  refine (issuance H _ F x b P s _ (p.W * ENNReal.ofReal (multiplier e)) h.ht h.hn ?_).mono
    (h.bound (by unfold multiplier; have := h.e0; positivity) le_rfl)
  intro K T ha
  rw [retried_exact]
  exact retried_tv h.within h.e0 T ha (h.reliable T ha) _ _ F K

#print axioms identified
#print axioms Fees.retried
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
