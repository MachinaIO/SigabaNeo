import PE.ExpLUT.ReductionOracleKeyChPost
import PE.ExpLUT.ReductionOracleSelMidStep

/-!
# The key channel: buffers of ring elements and one lemma per node

The tools of the proof of `KeyRun` (`PE.ExpLUT.ReductionKeyState`), after those of the middle of
`sel` (`PE.ExpLUT.ReductionOracleSelMidStep`):

* the layout sizes of the key code at the dimensions (`nL`, `nLp`, `nR`, `nV`, `kE`, `kL`, `KC`)
  and the equations `oe_*` of the corresponding named sizes;
* `KB`: the own buffers of ring elements that the own algorithm `key` reads or writes, with their
  lengths in ring elements (`KB.len`, `ownL_kb`) and widths (`ownW_kb`);
* `KRep F σ`: these buffers hold `σ`; `KOut`, `KEx`: runs ending in `pure` of a store of the same
  form; the chaining of sequences (`kx_out`, `kx_node`), loops with an invariant (`kx_loop`), and
  one lemma per ring Component (`ko_*`) and for samplers (`k_samp`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim
open Arch.EncRun Oracle

/-! ### The layout of the key code at the dimensions -/

section Layout

variable (D : Dims)

/-- The rows of `L` (the short columns of a simulation matrix): `W m̄ + W · 2b · 2K`. -/
abbrev nL : ℕ := 2 ^ D.b * D.mb + 2 ^ D.b * J2 D * C2 D
/-- The rows of a matrix `V_j`: `nL + 2K`. -/
abbrev nLp : ℕ := nL D + C2 D
/-- The ring elements of a simulation matrix (`nL × 2K`). -/
abbrev nR : ℕ := nL D * C2 D
/-- The ring elements of a matrix `V_j` (`nLp × 2K`). -/
abbrev nV : ℕ := nLp D * C2 D
/-- The offset of the helper coordinates `(i, k, c)` of a key. -/
abbrev kE : ℕ := 2 ^ D.b * BC D
/-- The offset of the last coordinates of a key. -/
abbrev kL : ℕ := kE D + 2 ^ D.b * J2 D * C2 D
/-- The ring elements of a key. -/
abbrev KC : ℕ := kL D + C2 D

end Layout

variable (C : Consts)

theorem oe_nL : C.oenv "nL" = nL C.D := by rw [oenv_nL, oe_W, oe_mb, oe_J2, oe_C2]
theorem oe_nLp : C.oenv "nLp" = nLp C.D := by rw [oenv_nLp, oe_nL, oe_C2]
theorem oe_nR : C.oenv "nR" = nR C.D := by rw [oenv_nR, oe_nL, oe_C2]
theorem oe_nV : C.oenv "nV" = nV C.D := by rw [oenv_nV, oe_nLp, oe_C2]
theorem oe_kE : C.oenv "kE" = kE C.D := by rw [oenv_kE, oe_W, oe_BC]
theorem oe_kL : C.oenv "kL" = kL C.D := by rw [oenv_kL, oe_kE, oe_W, oe_J2, oe_C2]
theorem oe_KC : C.oenv "KC" = KC C.D := by rw [oenv_KC, oe_kL, oe_C2]

/-! ### The buffers of ring elements -/

/-- The own buffers of ring elements of the own algorithm `key`. -/
inductive KB | mpk | ct | Zm | one | e10 | e01 | g0 | zero | Acur | Ak | Ar | Cm | Gc | Gt | Mid
  | R | Rp | Rr | Tx | VA | VC | VG | VM | VY | Vr | aG | ck | coef | dz | g2 | gk | key | key2
  | mj | mu | mu2 | r1 | sB | sv | tA | tR | tT | tg | tg2 | up | uu | yk | yk2 | zk
  deriving DecidableEq

/-- The name of a buffer. -/
def KB.name : KB → String
  | .mpk => "r.mpk" | .ct => "r.ct" | .Zm => "r.Zm" | .one => "r.one" | .e10 => "r.e10"
  | .e01 => "r.e01" | .g0 => "r.g0" | .zero => "r.zero" | .Acur => "r.Acur" | .Ak => "r.Ak"
  | .Ar => "r.Ar" | .Cm => "r.Cm" | .Gc => "r.Gc" | .Gt => "r.Gt" | .Mid => "r.Mid" | .R => "r.R"
  | .Rp => "r.Rp" | .Rr => "r.Rr" | .Tx => "r.Tx" | .VA => "r.VA" | .VC => "r.VC" | .VG => "r.VG"
  | .VM => "r.VM" | .VY => "r.VY" | .Vr => "r.Vr" | .aG => "r.aG" | .ck => "r.ck"
  | .coef => "r.coef" | .dz => "r.dz" | .g2 => "r.g2" | .gk => "r.gk" | .key => "r.key"
  | .key2 => "r.key2" | .mj => "r.mj" | .mu => "r.mu" | .mu2 => "r.mu2" | .r1 => "r.r1"
  | .sB => "r.sB" | .sv => "r.sv" | .tA => "r.tA" | .tR => "r.tR" | .tT => "r.tT" | .tg => "r.tg"
  | .tg2 => "r.tg2" | .up => "r.up" | .uu => "r.uu" | .yk => "r.yk" | .yk2 => "r.yk2"
  | .zk => "r.zk"

/-- The number of ring elements of a buffer. -/
def KB.len (D : Dims) (κ : ℕ) : KB → ℕ
  | .mpk => P D κ | .ct => Cc D κ | .Zm => nP D κ * D.mb | .one => 1 | .e10 => 2 | .e01 => 2
  | .g0 => C2 D | .zero => M4 D + 2 ^ D.b | .Acur => M4 D | .Ak => M4 D | .Ar => 2 ^ D.b * M4 D
  | .Cm => M4 D | .Gc => M4 D | .Gt => M4 D | .Mid => M4 D | .R => nR D | .Rp => nR D
  | .Rr => 2 ^ D.b * nR D | .Tx => nLp D | .VA => G4 D | .VC => G4 D | .VG => G4 D | .VM => G4 D
  | .VY => G4 D | .Vr => 2 ^ D.b * nV D | .aG => M4 D | .ck => C2 D | .coef => 2 ^ D.b
  | .dz => 2 ^ D.b | .g2 => C2 D | .gk => 2 ^ D.b | .key => KC D | .key2 => KC D | .mj => 1
  | .mu => 1 | .mu2 => 1 | .r1 => 1 | .sB => BC D | .sv => D.mb | .tA => M4 D | .tR => nR D
  | .tT => nLp D | .tg => 2 ^ D.b | .tg2 => 2 ^ D.b | .up => C2 D | .uu => 2 ^ D.b * D.K
  | .yk => 2 ^ D.b | .yk2 => 2 ^ D.b | .zk => 2 ^ D.b * D.K

theorem KB.name_inj {a b : KB} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [KB.name] at h)

/-- The declared length of a buffer in the own code. -/
def KB.raw : KB → Size
  | .mpk => .mul "P" "N" | .ct => .mul "Cc" "N" | .Zm => .mul (.mul "nP" "mb") "N"
  | .one => "N" | .e10 => .mul 2 "N" | .e01 => .mul 2 "N" | .g0 => .mul "C2" "N"
  | .zero => .mul (.add "M4" "W") "N" | .Acur => .mul "M4" "N" | .Ak => .mul "M4" "N"
  | .Ar => .mul (.mul "W" "M4") "N" | .Cm => .mul "M4" "N" | .Gc => .mul "M4" "N"
  | .Gt => .mul "M4" "N" | .Mid => .mul "M4" "N" | .R => .mul "nR" "N" | .Rp => .mul "nR" "N"
  | .Rr => .mul (.mul "W" "nR") "N" | .Tx => .mul "nLp" "N" | .VA => .mul "G4" "N"
  | .VC => .mul "G4" "N" | .VG => .mul "G4" "N" | .VM => .mul "G4" "N" | .VY => .mul "G4" "N"
  | .Vr => .mul (.mul "W" "nV") "N" | .aG => .mul "M4" "N" | .ck => .mul "C2" "N"
  | .coef => .mul "W" "N" | .dz => .mul "W" "N" | .g2 => .mul "C2" "N" | .gk => .mul "W" "N"
  | .key => .mul "KC" "N" | .key2 => .mul "KC" "N" | .mj => "N" | .mu => "N" | .mu2 => "N"
  | .r1 => "N" | .sB => .mul "BC" "N" | .sv => .mul "mb" "N" | .tA => .mul "M4" "N"
  | .tR => .mul "nR" "N" | .tT => .mul "nLp" "N" | .tg => .mul "W" "N" | .tg2 => .mul "W" "N"
  | .up => .mul "C2" "N" | .uu => .mul (.mul "W" "K") "N" | .yk => .mul "W" "N"
  | .yk2 => .mul "W" "N" | .zk => .mul (.mul "W" "K") "N"

set_option maxHeartbeats 4000000 in
theorem ownL_kraw (b : KB) : ownL C b.name = b.raw.eval C.κ C.oenv := by
  cases b <;> rfl

set_option maxHeartbeats 4000000 in
theorem ownW_kb (b : KB) : ownW C b.name = C.D.K := by
  cases b <;> exact (show ownW C _ = C.oenv "K" from rfl).trans (oe_K C)

theorem ownL_kb (b : KB) : ownL C b.name = b.len C.D C.κ * C.D.N := by
  rw [ownL_kraw]
  cases b <;> simp only [KB.raw, KB.len, Size.eval, oe_N, oe_P, oe_Cc, oe_nP, oe_mb, oe_J2, oe_C2,
    oe_M4, oe_G4, oe_CD, oe_BC, oe_W, oe_nL, oe_nLp, oe_nR, oe_nV, oe_KC, oe_K] <;> try ring
  all_goals simp [Size.eval]

theorem mem_kb (b : KB) : b.name ∈ ownNames C := by
  rw [ownNames_eq]; cases b <;> decide +kernel

/-! ### Representation of the contents -/


/-- **The key buffers of ring elements hold `σ`.** -/
def KRep (F : String → List ℕ) (σ : KB → ℕ → Rg C.D) : Prop :=
  ∀ b : KB, F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) (σ b)

variable {C}

theorem krep_upd {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (h : KRep C F σ) (bo : KB)
    (f : ℕ → Rg C.D) :
    KRep C (Function.update F bo.name (rlist C.D.N C.D.K (bo.len C.D C.κ) f))
      (Function.update σ bo f) := by
  intro b
  by_cases hb : b = bo
  · subst hb; simp
  · rw [Function.update_of_ne (fun e => hb (KB.name_inj e)), Function.update_of_ne hb]
    exact h b

theorem krep_congr {F : String → List ℕ} {σ τ : KB → ℕ → Rg C.D} (h : KRep C F σ)
    (h' : ∀ b, ∀ r < b.len C.D C.κ, σ b r = τ b r) : KRep C F τ := by
  intro b; rw [h b, rlist_congr (h' b)]

theorem kb_len_F {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (h : KRep C F σ) (b : KB) :
    (F b.name).length = b.len C.D C.κ * C.D.N := by
  rw [h b, length_rlistE]

theorem rd_kb {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (h : KRep C F σ) (b : KB)
    {i o c : ℕ} (hi : i = o * C.D.N) (hb : o + c ≤ b.len C.D C.κ) :
    ((F b.name).drop i).take (c * C.D.N) = rlist C.D.N C.D.K c (fun r => σ b (o + r)) := by
  rw [h b, hi]; exact take_drop_rlist _ hb

theorem krd_le {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (h : KRep C F σ) (b : KB)
    {i o c : ℕ} (hi : i = o * C.D.N) (hb : o + c ≤ b.len C.D C.κ) :
    i + c * C.D.N ≤ (F b.name).length := by
  rw [kb_len_F h, hi, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hb

variable (C) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **The run of a node**: `pure` of a store whose key buffers of ring elements hold `σ'`, the other
buffers unchanged. -/
def KOut (n : Node) (env : String → ℕ) (F : String → List ℕ) (σ' : KB → ℕ → Rg C.D) : Prop :=
  ∃ F', Node.run (rcircuit C A kA a) kA HB n env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ KRep C F' σ' ∧ ∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x

/-- A run of a list of nodes ending in a store with the property `Q`. -/
def KEx (ns : List Node) (env : String → ℕ) (F : String → List ℕ)
    (Q : (String → List ℕ) → Prop) : Prop :=
  ∃ F', Node.runAll (rcircuit C A kA a) kA HB ns env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ Q F'

variable {C A kA a s}

theorem kx_out {n : Node} {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {σ' : KB → ℕ → Rg C.D} {Q : (String → List ℕ) → Prop} (h : KOut C A kA a s n env F σ')
    (k : ∀ F', KRep C F' σ' → (∀ x, (∀ b : KB, b.name ≠ x) → F' x = F x) →
      KEx C A kA a s ns env F' Q) :
    KEx C A kA a s (n :: ns) env F Q := by
  obtain ⟨F', h1, h2, h3⟩ := h
  obtain ⟨F'', h4, h5⟩ := k F' h2 h3
  exact ⟨F'', by rw [Node.runAll_cons, h1, pure_bind, h4], h5⟩

theorem kx_nil {env : String → ℕ} {F : String → List ℕ} {Q : (String → List ℕ) → Prop}
    (h : Q F) : KEx C A kA a s [] env F Q :=
  ⟨F, by rw [Node.runAll_nil], h⟩

/-- A node given by its run and a store property, then the rest. -/
theorem kx_node {n : Node} {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {Q : (String → List ℕ) → Prop} {I : (String → List ℕ) → Prop}
    (h : ∃ F', Node.run (rcircuit C A kA a) kA HB n env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ I F')
    (k : ∀ F', I F' → KEx C A kA a s ns env F' Q) : KEx C A kA a s (n :: ns) env F Q := by
  obtain ⟨F', h1, h2⟩ := h
  obtain ⟨F'', h4, h5⟩ := k F' h2
  exact ⟨F'', by rw [Node.runAll_cons, h1, pure_bind, h4], h5⟩

/-- **A loop** with an invariant. -/
theorem kx_loop {i : String} {sz : Size} {body : Node} {env : String → ℕ}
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
theorem kx_seq {ns : List Node} {env : String → ℕ} {F : String → List ℕ}
    {Q : (String → List ℕ) → Prop} (h : KEx C A kA a s ns env F Q) :
    ∃ F', Node.run (rcircuit C A kA a) kA HB (.seq ns) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C F' ++ s.prefixed ap) ∧ Q F' := by
  rw [Node.run_seq]; exact h

/-! ### Calls -/

/-- **A call with one output of ring elements** and no coins. -/
theorem k_call {op : Op} {ps : List Size} {ins : List Ref} {bo : KB} {io : Index} {oo n : ℕ}
    {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D}
    (hrep : KRep C F σ)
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
    KOut C A kA a s (.call op ps ins [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n g)) := by
  refine ⟨_, ?_, krep_upd hrep bo (upd (σ bo) oo n g), fun x hx => ?_⟩
  · rw [run_call_own C A kA a op ps ins _ env F s hl1 (by simpa using hout.symm) hin hfit hreq
      (fun cs => by
        rw [hmean cs]
        refine ⟨by simp, ?_⟩
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
        rintro w rfl
        refine ⟨mem_kb C bo, ?_, ?_⟩
        · show io.eval kA env + _ ≤ _
          rw [hio, length_rlistE, kb_len_F hrep, ← Nat.add_mul]
          exact Nat.mul_le_mul_right _ hbo
        · intro y hy; rw [ownW_kb]; exact rlist_D_lt C.D g y hy)]
    simp only [hmean, hrand, sm_HB_coins_zero', pure_bind]
    congr 2
    simp only [updAll, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      updR]
    rw [hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]
  · exact Function.update_of_ne (fun e => hx bo e.symm) _ _

/-- The reads of a call with two ring inputs. -/
theorem krd2 {op : Op} {ps : List Size} {b0 b1 : KB} {i0 i1 : Index} {p0 p1 : Port}
    {env : String → ℕ} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (hrep : KRep C F σ)
    {o0 o1 c0 c1 : ℕ} (hin : op.component.inputs = [p0, p1])
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hc1 : p1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c1 * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + c1 ≤ b1.len C.D C.κ) :
    rdIns kA env F op ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }] =
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r)), rlist C.D.N C.D.K c1 (fun r => σ b1 (o1 + r))] := by
  simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
  rw [hc0, hc1, rd_kb hrep b0 hi0 hb0, rd_kb hrep b1 hi1 hb1]

theorem krd1 {op : Op} {ps : List Size} {b0 : KB} {i0 : Index} {p0 : Port}
    {env : String → ℕ} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (hrep : KRep C F σ)
    {o0 c0 : ℕ} (hin : op.component.inputs = [p0])
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ) :
    rdIns kA env F op ps [{ buf := b0.name, idx := i0 }] =
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r))] := by
  simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
  rw [hc0, rd_kb hrep b0 hi0 hb0]

/-- **A call with two ring inputs and one ring output.** -/
theorem k_call2 {op : Op} {ps : List Size} {b0 b1 bo : KB} {i0 i1 io : Index} {p0 p1 : Port}
    {o0 o1 oo c0 c1 n : ℕ} {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ}
    {σ : KB → ℕ → Rg C.D} (hrep : KRep C F σ)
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
    KOut C A kA a s (.call op ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
      [{ buf := bo.name, idx := io }]) env F (Function.update σ bo (upd (σ bo) oo n g)) := by
  have hrd := krd2 (kA := kA) (ps := ps) hrep hin hc0 hc1 hi0 hb0 hi1 hb1
  refine k_call hrep (by simp [hin]) hout ?_ ?_ (hreq _) hrand (fun cs => by rw [hrd]; exact hmean cs)
    hio hbo
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl)
    · exact ⟨mem_kb C b0, by rw [hc0]; exact krd_le hrep b0 hi0 hb0⟩
    · exact ⟨mem_kb C b1, by rw [hc1]; exact krd_le hrep b1 hi1 hb1⟩
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q (rfl | rfl) x hx
    · rw [hw0]; exact rlist_D_lt C.D _ x hx
    · rw [hw1]; exact rlist_D_lt C.D _ x hx

/-- **A call with one ring input and one ring output.** -/
theorem k_call1 {op : Op} {ps : List Size} {b0 bo : KB} {i0 io : Index} {p0 : Port}
    {o0 oo c0 n : ℕ} {g : ℕ → Rg C.D} {env : String → ℕ} {F : String → List ℕ}
    {σ : KB → ℕ → Rg C.D} (hrep : KRep C F σ)
    (hin : op.component.inputs = [p0]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (ps.map (·.eval kA env))) = c0 * C.D.N)
    (hw0 : p0.width.eval 0 (op.component.env (ps.map (·.eval kA env))) = C.D.K)
    (hreq : ∀ xs, op.component.require (ps.map (·.eval kA env)) xs = true)
    (hrand : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval kA env))
      [rlist C.D.N C.D.K c0 (fun r => σ b0 (o0 + r))] cs = [rlist C.D.N C.D.K n g])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + c0 ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    KOut C A kA a s (.call op ps [{ buf := b0.name, idx := i0 }]
      [{ buf := bo.name, idx := io }]) env F (Function.update σ bo (upd (σ bo) oo n g)) := by
  have hrd := krd1 (kA := kA) (ps := ps) hrep hin hc0 hi0 hb0
  refine k_call hrep (by simp [hin]) hout ?_ ?_ (hreq _) hrand (fun cs => by rw [hrd]; exact hmean cs)
    hio hbo
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q rfl
    exact ⟨mem_kb C b0, by rw [hc0]; exact krd_le hrep b0 hi0 hb0⟩
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro q rfl x hx
    rw [hw0]; exact rlist_D_lt C.D _ x hx

/-- **A copy between ring buffers.** -/
theorem ko_copy {b0 bo : KB} {i0 io : Index} {c : Size} {o0 oo n : ℕ} {env : String → ℕ}
    {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} (hrep : KRep C F σ)
    (hc : c.eval kA env = n * C.D.N)
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ) :
    KOut C A kA a s (.copy { buf := bo.name, idx := io } { buf := b0.name, idx := i0 } c) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => σ b0 (o0 + r))) := by
  have hrd : ((F b0.name).drop (i0.eval kA env)).take (c.eval kA env) =
      rlist C.D.N C.D.K n (fun r => σ b0 (o0 + r)) := by
    rw [hc]; exact rd_kb hrep b0 hi0 hb0
  refine ⟨_, ?_, krep_upd hrep bo (upd (σ bo) oo n fun r => σ b0 (o0 + r)), fun x hx =>
    Function.update_of_ne (fun e => hx bo e.symm) _ _⟩
  rw [run_copy_own C A kA a _ _ c env F s (mem_kb C b0) (by rw [hc]; exact krd_le hrep b0 hi0 hb0)
    (mem_kb C bo) (by rw [hc]; exact krd_le hrep bo hio hbo)
    (by rw [hrd, ownW_kb]; exact rlist_D_lt C.D _)]
  congr 2
  simp only [updR]
  rw [hrd, hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]

/-! ### The Components -/

variable {env : String → ℕ} {ps : List Size} {b0 b1 bo : KB} {i0 i1 io : Index}
  {o0 o1 oo : ℕ} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D}

theorem ko_RAdd {n : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    KOut C A kA a s (.call ⟨RAdd, RAdd.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r + f1 r)) :=
  k_call2 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RAdd C.D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem ko_RSub {n : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < n, σ b1 (o1 + r) = f1 r) :
    KOut C A kA a s (.call ⟨RSub, RSub.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => f0 r - f1 r)) :=
  k_call2 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_RSub C.D cs n f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem ko_ScaleG {mm : ℕ} (f0 f1 : ℕ → Rg C.D) (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [mm, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + mm ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + 2 ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + mm * (2 * C.D.K) ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < mm, σ b0 (o0 + r) = f0 r) (hf1 : ∀ r < 2, σ b1 (o1 + r) = f1 r) :
    KOut C A kA a s (.call ⟨ScaleG, ScaleG.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (mm * (2 * C.D.K)) fun q =>
        f0 (q / (2 * C.D.K)) * f1 (q % (2 * C.D.K) / C.D.K) * gad C.D.N C.D.K (q % C.D.K))) :=
  k_call2 (c0 := mm) (c1 := 2) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0, rlist_congr hf1]; exact meaning_ScaleG C.D cs mm f0 f1)
    hi0 hb0 hi1 hb1 hio hbo

theorem ko_MatMulT {mm n p : ℕ} (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [mm, n, p, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + mm * n ≤ b0.len C.D C.κ)
    (hi1 : i1.eval kA env = o1 * C.D.N) (hb1 : o1 + p * n ≤ b1.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + mm * p ≤ bo.len C.D C.κ) :
    KOut C A kA a s (.call ⟨MatMulT, MatMulT.tm⟩ ps [{ buf := b0.name, idx := i0 }, { buf := b1.name, idx := i1 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (mm * p)
        (mmF C.D n p (fun r => σ b0 (o0 + r)) (fun r => σ b1 (o1 + r))))) := by
  refine k_call2 (c0 := mm * n) (c1 := p * n) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl) ?_
    hi0 hb0 hi1 hb1 hio hbo
  intro cs
  rw [hps]
  exact meaning_MatMulT C.D cs mm n p _ _

theorem ko_Aut {n W j neg : ℕ} (f0 : ℕ → Rg C.D) (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K, W, j, neg])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < n, σ b0 (o0 + r) = f0 r) :
    KOut C A kA a s (.call ⟨Aut, Aut.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo n fun r => sigmaE C.D.N C.D.K W (expOf W j neg) (f0 r))) :=
  k_call1 hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_Aut C.D cs n W j neg f0)
    hi0 hb0 hio hbo

theorem ko_GInvT {n : ℕ} (f0 : ℕ → Rg C.D) (hrep : KRep C F σ)
    (hps : ps.map (·.eval kA env) = [n, C.D.N, C.D.K])
    (hi0 : i0.eval kA env = o0 * C.D.N) (hb0 : o0 + 2 * n ≤ b0.len C.D C.κ)
    (hio : io.eval kA env = oo * C.D.N) (hbo : oo + n * (2 * C.D.K) ≤ bo.len C.D C.κ)
    (hf0 : ∀ r < 2 * n, σ b0 (o0 + r) = f0 r) :
    KOut C A kA a s (.call ⟨GInvT, GInvT.tm⟩ ps [{ buf := b0.name, idx := i0 }]
        [{ buf := bo.name, idx := io }]) env F
      (Function.update σ bo (upd (σ bo) oo (n * (2 * C.D.K)) fun q =>
        binaryDigit (f0 (q % (2 * C.D.K) / C.D.K * n + q / (2 * C.D.K))) (q % C.D.K))) :=
  k_call1 (c0 := 2 * n) hrep rfl rfl (by rw [hps]; rfl) (by rw [hps]; rfl) (fun _ => rfl) (by rw [hps]; rfl)
    (fun cs => by rw [hps, rlist_congr hf0]; exact meaning_GInvT C.D cs n f0)
    hi0 hb0 hio hbo

/-- **A sampler** writing ring elements. -/
theorem k_samp {op : Op} {n : ℕ} {g : List Bool → ℕ → Rg C.D} (hrep : KRep C F σ)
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
      refine ⟨mem_kb C bo, ?_, ?_⟩
      · show io.eval kA env + _ ≤ _
        rw [hio, length_rlistE, kb_len_F hrep, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ hbo
      · intro y hy; rw [ownW_kb]; exact rlist_D_lt C.D _ y hy)]
  simp only [hrd, hmean]
  congr 1; funext cs
  congr 2
  simp only [updAll, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, updR]
  rw [hrep bo, show io.eval kA env = oo * C.D.N from hio, rlist_write _ _ hbo]


end AdvancedCryptography.ExpLUT.Red.Key

end
