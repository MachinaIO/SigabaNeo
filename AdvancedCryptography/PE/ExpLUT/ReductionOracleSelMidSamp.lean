import SigabaNeoStd.Circuit.RingOps.Sampling
import PE.ExpLUT.ReductionOracleSelMidStep

/-!
# The middle of `sel`: the samplers

The first eight nodes of the middle draw `B⁽²⁾` (the second row of `B`), `H⁽²⁾`, `d₂`, the four
flooding errors and the programming bits (`samp_phase`): the run is the eight draws of coins, then
the rest of the middle on the store written by the samplers (`wr1` applied eight times).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-! ### The samplers on ring elements -/

/-- The uniform ring elements of `SampleU` from the coins `cs`. -/
def uR (D : Dims) (cs : List Bool) : ℕ → Rg D :=
  fun r => Samplers.ringOf D D.K (uCoef D.K) (Samplers.block (D.N * D.K) cs r)

/-- The flooding ring elements of `SampleFlood` (`B` coins per coefficient). -/
def flR (D : Dims) (B : ℕ) (cs : List Bool) : ℕ → Rg D :=
  fun r => Samplers.ringOf D B (floodCoef D.K B) (Samplers.block (D.N * B) cs r)

/-- The bits of `SampleBit` as ring elements. -/
def bitR (D : Dims) (cs : List Bool) : ℕ → Rg D := fun r => bitVal (Samplers.bit cs r)

private theorem sampleU_eq (D : Dims) (n : ℕ) (cs : List Bool) :
    SampleU.meaning [n, D.N, D.K] [] cs = [rlist D.N D.K n (uR D cs)] :=
  meaning_SampleU D.N D.K n cs

private theorem sampleFlood_eq (D : Dims) (n B : ℕ) (cs : List Bool) :
    SampleFlood.meaning [n, D.N, D.K, B] [] cs = [rlist D.N D.K n (flR D B cs)] :=
  meaning_SampleFlood D.N D.K n B cs

private theorem sampleBit_eq (D : Dims) (n : ℕ) (cs : List Bool) :
    SampleBit.meaning [n, D.N, D.K] [] cs = [rlist D.N D.K n (bitR D cs)] := rfl

variable {C : Consts}

/-- One write of ring elements into the contents and their meaning. -/
def wr1 (p : (String → List ℕ) × (SB → ℕ → Rg C.D)) (bo : SB) (oo n : ℕ) (g : ℕ → Rg C.D) :
    (String → List ℕ) × (SB → ℕ → Rg C.D) :=
  (Function.update p.1 bo.name (rlist C.D.N C.D.K (bo.len C.D C.κ) (upd (p.2 bo) oo n g)),
    Function.update p.2 bo (upd (p.2 bo) oo n g))

theorem srep_wr1 {p : (String → List ℕ) × (SB → ℕ → Rg C.D)} (h : SRep C p.1 p.2) (bo : SB)
    (oo n : ℕ) (g : ℕ → Rg C.D) : SRep C (wr1 p bo oo n g).1 (wr1 p bo oo n g).2 :=
  srep_upd h bo _

theorem wr1_other (p : (String → List ℕ) × (SB → ℕ → Rg C.D)) (bo : SB) (oo n : ℕ)
    (g : ℕ → Rg C.D) {x : String} (hx : ∀ b : SB, b.name ≠ x) : (wr1 p bo oo n g).1 x = p.1 x :=
  Function.update_of_ne (fun e => hx bo e.symm) _ _

/-- The contents and their meaning after the eight samplers, from the coins `c1, …, c8`. -/
def sampP (p0 : (String → List ℕ) × (SB → ℕ → Rg C.D)) (c1 c2 c3 c4 c5 c6 c7 c8 : List Bool) :
    (String → List ℕ) × (SB → ℕ → Rg C.D) :=
  let D := C.D; let κ := C.κ; let fl := floodBits C.S C.κ
  let p1 := wr1 p0 .mpk2 (BC D) (BC D) (uR D c1)
  let p2 := wr1 p1 .hh2 0 (J2 D * C2 D) (uR D c2)
  let p3 := wr1 p2 .mpk2 (od D κ + 1) 1 (uR D c3)
  let p4 := wr1 p3 .ct2 (cca D) (D.b * CD D) (flR D fl c4)
  let p5 := wr1 p4 .ct2 (ccb D) (κ * C2 D) (flR D fl c5)
  let p6 := wr1 p5 .ct2 (cci D κ) (κ * CD D) (flR D fl c6)
  let p7 := wr1 p6 .ct2 (cc0 D κ) (C2 D) (flR D fl c7)
  wr1 p7 .Z2 0 (nP D κ * D.mb) (bitR D c8)

theorem srep_sampP {p0 : (String → List ℕ) × (SB → ℕ → Rg C.D)} (h : SRep C p0.1 p0.2)
    (c1 c2 c3 c4 c5 c6 c7 c8 : List Bool) :
    SRep C (sampP p0 c1 c2 c3 c4 c5 c6 c7 c8).1 (sampP p0 c1 c2 c3 c4 c5 c6 c7 c8).2 := by
  unfold sampP
  repeat first | exact h | apply srep_wr1

theorem sampP_other (p0 : (String → List ℕ) × (SB → ℕ → Rg C.D)) (c1 c2 c3 c4 c5 c6 c7 c8 : List Bool)
    {x : String} (hx : ∀ b : SB, b.name ≠ x) : (sampP p0 c1 c2 c3 c4 c5 c6 c7 c8).1 x = p0.1 x := by
  unfold sampP
  simp only [wr1_other _ _ _ _ _ hx]

/-- The rest of the middle after the samplers. -/
def detBody (C : Consts) : List Node := (selMidBody C).drop 8

theorem selMidBody_split (C : Consts) : selMidBody C = (selMidBody C).take 8 ++ detBody C :=
  (List.take_append_drop 8 _).symm

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- One sampler, then the rest. -/
theorem samp_step {op : Op} {ps : List Size} {bo : SB} {io : Index} {oo n : ℕ}
    {g : List Bool → ℕ → Rg C.D} {env : String → ℕ} {p : (String → List ℕ) × (SB → ℕ → Rg C.D)}
    {ns : List Node} (h : SRep C p.1 p.2)
    (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : op.component.require (ps.map (·.eval kA env)) [] = true)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env)) [] cs = [rlist C.D.N C.D.K n (g cs)])
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    Node.runAll (rcircuit C A kA a) kA HB (.call op ps [] [{ buf := bo.name, idx := io }] :: ns) env
        (Eg C p.1 ++ s.prefixed ap) =
      HB.coins (op.component.randAt (ps.map (·.eval kA env))) >>= fun cs =>
        Node.runAll (rcircuit C A kA a) kA HB ns env (Eg C (wr1 p bo oo n (g cs)).1 ++ s.prefixed ap) := by
  rw [Node.runAll_cons, s_samp (A := A) (kA := kA) (a := a) (s := s) h hin hout hreq hmean hio hbo,
    bind_assoc]
  simp only [pure_bind]
  rfl

macro "pse" : tactic => `(tactic| simp only [List.map_cons, List.map_nil, Size.eval, oe_BC, oe_N,
  oe_K, oe_J2, oe_C2, oe_b, oe_CD, oe_kk, oe_fl, oe_nP, oe_mb, oe_M4, oe_G4, oe_W])

macro "ixe" : tactic => `(tactic| (simp only [Index.eval, Size.eval, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, bindVar, ite_true, eq_self_iff_true, ite_true, oe_N, oe_BC, oe_od, oe_cca, oe_ccb, oe_cci,
  oe_cc0, oe_ccm, oe_oH, oe_C2, oe_M4, oe_ch, oe_oR0, oe_oA0, oe_oa, oe_oIn, oe_oAin, oe_CD,
  oe_AD, oe_oAu, oe_oAaut]) <;> ring)

theorem oe_S' : C.oenv "S" = C.S := oenv_S C

macro "sze" : tactic => `(tactic| simp only [Size.eval, oe_BC, oe_N, oe_C2, oe_M4, oe_J2, oe_kk,
  oe_b, oe_CD, oe_AD, oe_G4])

theorem randU (n N K : ℕ) : ({ component := SampleU, impl := SampleU.tm } : Op).component.randAt [n, N, K] =
    n * N * K := rfl
theorem randF (n N K B : ℕ) :
    ({ component := SampleFlood, impl := SampleFlood.tm } : Op).component.randAt [n, N, K, B] = n * N * B := rfl
theorem randB (n N K : ℕ) : ({ component := SampleBit, impl := SampleBit.tm } : Op).component.randAt [n, N, K] =
    n := rfl

macro "bnd" : tactic => `(tactic| (simp only [SB.len, P, od, oAaut, oAin, oA0, oa, oH, Cc, ccm,
  cc0, cci, ccb, cca, ch, nP, oAu, oIn, oR0, BC, J2, C2, M4, CD, AD, G4] at *; omega))

/-- **The samplers**: eight draws of coins, then the rest of the middle. -/
theorem samp_phase (env : String → ℕ) (p0 : (String → List ℕ) × (SB → ℕ → Rg C.D))
    (h : SRep C p0.1 p0.2) :
    Node.runAll (rcircuit C A kA a) kA HB (selMidBody C) env (Eg C p0.1 ++ s.prefixed ap) =
      HB.coins (BC C.D * C.D.N * C.D.K) >>= fun c1 =>
      HB.coins (J2 C.D * C2 C.D * C.D.N * C.D.K) >>= fun c2 =>
      HB.coins (1 * C.D.N * C.D.K) >>= fun c3 =>
      HB.coins (C.D.b * CD C.D * C.D.N * floodBits C.S C.κ) >>= fun c4 =>
      HB.coins (C.κ * C2 C.D * C.D.N * floodBits C.S C.κ) >>= fun c5 =>
      HB.coins (C.κ * CD C.D * C.D.N * floodBits C.S C.κ) >>= fun c6 =>
      HB.coins (C2 C.D * C.D.N * floodBits C.S C.κ) >>= fun c7 =>
      HB.coins (nP C.D C.κ * C.D.mb) >>= fun c8 =>
        Node.runAll (rcircuit C A kA a) kA HB (detBody C) env
          (Eg C (sampP p0 c1 c2 c3 c4 c5 c6 c7 c8).1 ++ s.prefixed ap) := by
  have hK := C.D.K_pos
  rw [selMidBody_split]
  simp only [selMidBody, List.take, List.cons_append, List.nil_append]
  have e1 : ([oc C "BC", oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [BC C.D, C.D.N, C.D.K] := by pse
  rw [samp_step A kA a s (oo := BC C.D) (n := BC C.D) h rfl rfl rfl
    (fun cs => by rw [e1]; exact sampleU_eq C.D (BC C.D) cs) (by ixe) (by bnd)]
  rw [e1, randU]
  refine congrArg _ (funext fun c1 => ?_)
  have h1 := srep_wr1 h .mpk2 (BC C.D) (BC C.D) (uR C.D c1)
  have e2 : ([.mul (oc C "J2") (oc C "C2"), oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [J2 C.D * C2 C.D, C.D.N, C.D.K] := by pse
  rw [samp_step A kA a s (oo := 0) (n := J2 C.D * C2 C.D) h1 rfl rfl rfl
    (fun cs => by rw [e2]; exact sampleU_eq C.D (J2 C.D * C2 C.D) cs) (by ixe) (by bnd)]
  rw [e2, randU]
  refine congrArg _ (funext fun c2 => ?_)
  have h2 := srep_wr1 h1 .hh2 0 (J2 C.D * C2 C.D) (uR C.D c2)
  have e3 : ([.const 1, oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [1, C.D.N, C.D.K] := by pse
  rw [samp_step A kA a s (oo := od C.D C.κ + 1) (n := 1) h2 rfl rfl rfl
    (fun cs => by rw [e3]; exact sampleU_eq C.D 1 cs) (by ixe) (by bnd)]
  rw [e3, randU]
  refine congrArg _ (funext fun c3 => ?_)
  have h3 := srep_wr1 h2 .mpk2 (od C.D C.κ + 1) 1 (uR C.D c3)
  have e4 : ([.mul (oc C "b") (oc C "CD"), oc C "N", oc C "K", oc C "fl"] : List Size).map
      (·.eval kA env) = [C.D.b * CD C.D, C.D.N, C.D.K, floodBits C.S C.κ] := by pse
  rw [samp_step A kA a s (oo := cca C.D) (n := C.D.b * CD C.D) h3 rfl rfl rfl
    (fun cs => by rw [e4]; exact sampleFlood_eq C.D _ (floodBits C.S C.κ) cs) (by ixe) (by bnd)]
  rw [e4, randF]
  refine congrArg _ (funext fun c4 => ?_)
  have h4 := srep_wr1 h3 .ct2 (cca C.D) (C.D.b * CD C.D) (flR C.D (floodBits C.S C.κ) c4)
  have e5 : ([.mul (oc C "kk") (oc C "C2"), oc C "N", oc C "K", oc C "fl"] : List Size).map
      (·.eval kA env) = [C.κ * C2 C.D, C.D.N, C.D.K, floodBits C.S C.κ] := by pse
  rw [samp_step A kA a s (oo := ccb C.D) (n := C.κ * C2 C.D) h4 rfl rfl rfl
    (fun cs => by rw [e5]; exact sampleFlood_eq C.D (C.κ * C2 C.D) (floodBits C.S C.κ) cs)
    (by ixe) (by bnd)]
  rw [e5, randF]
  refine congrArg _ (funext fun c5 => ?_)
  have h5 := srep_wr1 h4 .ct2 (ccb C.D) (C.κ * C2 C.D) (flR C.D (floodBits C.S C.κ) c5)
  have e6 : ([.mul (oc C "kk") (oc C "CD"), oc C "N", oc C "K", oc C "fl"] : List Size).map
      (·.eval kA env) = [C.κ * CD C.D, C.D.N, C.D.K, floodBits C.S C.κ] := by pse
  rw [samp_step A kA a s (oo := cci C.D C.κ) (n := C.κ * CD C.D) h5 rfl rfl rfl
    (fun cs => by rw [e6]; exact sampleFlood_eq C.D (C.κ * CD C.D) (floodBits C.S C.κ) cs)
    (by ixe) (by bnd)]
  rw [e6, randF]
  refine congrArg _ (funext fun c6 => ?_)
  have h6 := srep_wr1 h5 .ct2 (cci C.D C.κ) (C.κ * CD C.D) (flR C.D (floodBits C.S C.κ) c6)
  have e7 : ([oc C "C2", oc C "N", oc C "K", oc C "fl"] : List Size).map
      (·.eval kA env) = [C2 C.D, C.D.N, C.D.K, floodBits C.S C.κ] := by pse
  rw [samp_step A kA a s (oo := cc0 C.D C.κ) (n := C2 C.D) h6 rfl rfl rfl
    (fun cs => by rw [e7]; exact sampleFlood_eq C.D (C2 C.D) (floodBits C.S C.κ) cs)
    (by ixe) (by bnd)]
  rw [e7, randF]
  refine congrArg _ (funext fun c7 => ?_)
  have h7 := srep_wr1 h6 .ct2 (cc0 C.D C.κ) (C2 C.D) (flR C.D (floodBits C.S C.κ) c7)
  have e8 : ([.mul (oc C "nP") (oc C "mb"), oc C "N", oc C "K"] : List Size).map
      (·.eval kA env) = [nP C.D C.κ * C.D.mb, C.D.N, C.D.K] := by pse
  rw [samp_step A kA a s (oo := 0) (n := nP C.D C.κ * C.D.mb) h7 rfl rfl rfl
    (fun cs => by rw [e8]; exact sampleBit_eq C.D (nP C.D C.κ * C.D.mb) cs)
    (by ixe) (by bnd)]
  rw [e8, randB]
  rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
