import PE.ExpLUT.ReductionKeyBase
import PE.ExpLUT.ReductionKeyMath

/-!
# The run of the own algorithm `key`: the interface of the parts

`KeyRun` (`PE.ExpLUT.ReductionKeyMath`) is the symbolic run of `.seq [ownNode C "key", clear1 C]`.
By `ownNode_key` the body is `keyHead C ++ keyMid C ++ keyEnd`; this file cuts `keyMid C` into
three segments (`keyMid_split`) and states what each part computes, on the contents `F` of the own
buffers and the ring elements `σ` of the buffers `KB` (`KRep`):

* `HeadSpec`: `keyHead` on the encoding with the query word of a predicate `C` that does not
  authorize the selected attribute: `vok = 1`, the tables of `F = bp C`, the states and table
  addresses of the run of `F` on the attribute, the view and the programming rows in `mpk`, `ct`,
  `Zm`, the constants, and every scratch buffer of ring elements zero;
* `SimLoopSpec` (`simSeg`, the first three nodes of `keyMid`): `Acur = A_F = EvalPK(F, mpk)` and
  `R = R̂_F = simKey` (`PE.ExpLUT.SimEval`);
* `VLoopSpec` (`vSeg`, the next three nodes): the blocks `j < W` of `Vr` are `V_j = vRounds`
  (`PE.ExpLUT.SimTrap`);
* `TrapSpec` (`trapSeg`, the rest of `keyMid`): the box coins, one try of box rejection with the
  simulated trapdoor `simTrap R̂` (`keyTryR`), and the answer word in `ans`;
* `ClearSpec`: `keyEnd` and `clear1` leave `withAns` of the encoding.

`keyRun_of_parts` proves `KeyRun` from the five parts, and `keyLaw_of_parts` the key law
`KeyLaw Sw Growing.width_pos Hide.keyWI`.

Layout of the matrices in the buffers (as in `PE.ExpLUT.ReductionOwn`): a `2 × 2K` matrix row-major
(`MatAtK`, entry `(a, c)` at `a · 2K + cIdx c`), a simulation matrix row-major `nL × 2K` with
the rows `LCol` at `lIdx` (`SimAt`), a matrix `V = [V.1; V.2]` with `nL + 2K` rows (`VAt`), a
list of ring elements entry by entry (`ListAt`), the programming rows `Zm` (`ZmAt`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Cslib.Probability
open Arch Dim Samplers Bounds Arch.EncRun Oracle
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

/-! ### The segments of `keyMid` -/

section Segments

variable (C : Consts)

/-- The simulated evaluation: `Acur = A₀`, `R = R₀`, then the `κ` steps `SimStep`. -/
def simSeg : List Node := (keyMid C).take 3

/-- The matrices `V_j`: `V₁ = (−R; I)`, then the rounds `VPK`. -/
def vSeg : List Node := ((keyMid C).drop 3).take 3

/-- The box coins, the simulated trapdoor, the test and the answer word. -/
def trapSeg : List Node := (keyMid C).drop 6

theorem keyMid_split : keyMid C = simSeg C ++ vSeg C ++ trapSeg C := by
  have e : (keyMid C).drop 6 = ((keyMid C).drop 3).drop 3 := by rw [List.drop_drop]
  rw [simSeg, vSeg, trapSeg, e, List.append_assoc, List.take_append_drop, List.take_append_drop]

end Segments

/-! ### The matrices in buffers -/

section Layout

variable (D : Dims)

/-- The index of a gadget column `(r, i)`: `r τ + i`. -/
def cIdx {τ : ℕ} (c : Col τ) : ℕ := (c.1 : ℕ) * τ + c.2

/-- The index of a helper `(t, s)`: `2 t + s`. -/
def jI (k : Jh D) : ℕ := (k.1 : ℕ) * 2 + k.2

/-- The index of a row of `L`: `(i, w)` at `i m̄ + w`, `(i, k, c)` at `W m̄ + (i 2b + k) 2K + c`. -/
def lIdx : LCol (Wb D) (Jh D) (setting D).τ (setting D).E.W → ℕ
  | .inl (i, w) => i * D.mb + w
  | .inr (i, k, c) => 2 ^ D.b * D.mb + ((i : ℕ) * J2 D + jI D k) * C2 D + cIdx c

/-- The `2 × 2K` matrix `A` at element `o` of the ring elements `f`, row-major. -/
def MatAtK (f : ℕ → Rg D) (o : ℕ) (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : Prop :=
  ∀ (a : Fin 2) (c : Col (setting D).τ), f (o + ((a : ℕ) * C2 D + cIdx c)) = A a c

/-- The simulation matrix `R` at element `o`, row-major `nL × 2K`. -/
def SimAt (f : ℕ → Rg D) (o : ℕ) (R : SimMat (Wb D) (Jh D) (setting D)) : Prop :=
  ∀ (l : LCol (Wb D) (Jh D) (setting D).τ (setting D).E.W) (c : Col (setting D).τ),
    f (o + (lIdx D l * C2 D + cIdx c)) = R l c

/-- The matrix `V = [V.1; V.2]` at element `o`, row-major `(nL + 2K) × 2K`. -/
def VAt (f : ℕ → Rg D) (o : ℕ) (V : VMat (Wb D) (Jh D) (setting D)) : Prop :=
  SimAt D f o V.1 ∧ ∀ (r c : Col (setting D).τ),
    f (o + ((nL D + cIdx r) * C2 D + cIdx c)) = V.2 r c

/-- The list of ring elements `l`, entry by entry. -/
def ListAt (f : ℕ → Rg D) (l : List (Rg D)) : Prop := ∀ p < l.length, f p = l.getD p 0

/-- The programming rows of the bits `zr`: row `i` of the order `prL` at `i m̄`. -/
def ZmAt (κ : ℕ) (f : ℕ → Rg D) (zr : PrI (setting D) (Pos κ) → Wb D → Bool) : Prop :=
  ∀ (p : PrI (setting D) (Pos κ)) (w : Wb D), f ((prL D κ).idxOf p * D.mb + w) = bitVal (zr p w)

/-- The first `n` ring elements are zero. -/
def ZeroAt (f : ℕ → Rg D) (n : ℕ) : Prop := ∀ r < n, f r = 0

/-- The first row of the gadget: `g_q` for `q < K`, then `0` (as `Arch.g0F`). -/
def g0F : ℕ → Rg D := fun q => if q < D.K then gad D.N D.K q else 0

/-- The lookup tables of the steps `i < κ`, `W` entries each (as `Arch.tabL`). -/
def tabL (S κ : ℕ) (F : BP (Pos κ)) : List ℕ :=
  (List.range κ).flatMap fun i => (List.range (2 ^ (dims S κ).b)).map fun u => F.table i u

/-- The modes of the steps: `1` at the last one (as `Arch.modeL`). -/
def modeL (κ : ℕ) : List ℕ := (List.range κ).map fun i => if i + 1 < κ then 0 else 1

end Layout

/-! ### One try with a given simulation matrix -/

section Try

variable (S κ : ℕ)

/-- **One try of box rejection with the simulated trapdoor `simTrap R̂`** at the proposal `p`
(`keyTry` with the simulation matrix as a parameter). -/
def keyTryR (mpk : MPKt (dims S κ) κ) (F : BP (Pos κ)) (Rh : SimMat (Wb (dims S κ)) (Jh (dims S κ))
    (setting (dims S κ))) (p : PI (dims S κ) → Rg (dims S κ)) :
    Option ((PI (dims S κ) → Rg (dims S κ)) × (ZI (dims S κ) → Rg (dims S κ))) :=
  let T := simTrap (helperMap (dims S κ)) mpk F Rh
  let z := Samplers.dec S κ (keyTarget mpk - pubShort (helperMap (dims S κ)) mpk F p)
  if p - T z ∈ Samplers.Small S κ then some (p - T z, z) else none

theorem keyTry_eq (mpk : MPKt (dims S κ) κ) (ct : CTt (dims S κ) κ) (x : Pos κ → ℕ)
    (zr : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) (F : BP (Pos κ))
    (p : PI (dims S κ) → Rg (dims S κ)) :
    keyTry S κ mpk ct x zr F p =
      keyTryR S κ mpk F (simKey (helperMap (dims S κ)) mpk F ct x (progOf zr)) p := rfl

/-- Four maps of a law, from one pointwise equation (with the intermediate types fixed by the
right side). -/
theorem map4 {α β γ δ ε : Type} (p : PMF α) (f : α → β) (g : β → γ) (h : γ → δ) (k : δ → ε)
    (F : α → ε) (hF : ∀ a, F a = k (h (g (f a)))) :
    p.map F = (((p.map f).map g).map h).map k := by
  simp only [PMF.map_comp]
  congr 1
  funext a
  exact hF a

/-- `keyCoinLaw` at a positive length, mapped, as one map of the box coins through `keyTryR`. -/
theorem keyCoinLaw_map {β : Type} (S : ℕ) (hS : 0 < S) (t : ℕ) (mpk : MPKt (dims S (t + 1)) (t + 1))
    (ct : CTt (dims S (t + 1)) (t + 1)) (x : Pos (t + 1) → ℕ)
    (zr : PrI (setting (dims S (t + 1))) (Pos (t + 1)) → Wb (dims S (t + 1)) → Bool)
    (Cd : (PC S (t + 1) hS).Desc) (E : List Bool → β) :
    (coins (keyCoins S (t + 1))).map (fun cs => E (skWord (dims S (t + 1)) mpk
        (keyOfOutput (keyTryR S (t + 1) mpk (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S t))
          (simKey (helperMap (dims S (t + 1))) mpk
            (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S t)) ct x (progOf zr))
          (proposal S (t + 1) (boxBits S (t + 1)) cs))))) =
    (keyCoinLaw S hS (t + 1) mpk ct x zr Cd).map E :=
  map4 _ _ _ _ _ _ (fun _ => rfl)
end Try

/-! ### The buffers each segment writes -/

/-- The buffers of ring elements the simulated evaluation writes. -/
def simW : List KB :=
  [.Acur, .R, .VA, .Ar, .Cm, .VC, .Rr, .sv, .mu, .mu2, .coef, .Ak, .Mid, .VM, .Rp, .Gc, .g2, .mj,
   .aG, .VG, .tA, .tR]

/-- The buffers of ring elements the computation of the `V_j` writes. -/
def vW : List KB := [.Vr, .ck, .Gt, .VY]

/-- The buffers the box rejection writes. -/
def trapNames : List String :=
  ["r.key", "r.key2", "r.sB", "r.yk", "r.yk2", "r.ck", "r.r1", "r.gk", "r.tg2", "r.tg", "r.zk",
   "r.dz", "r.uu", "r.up", "r.tT", "r.Tx", "r.bok", "r.tok", "r.ans"]

/-- The buffers the head writes. -/
def headNames : List String := ["r.vok", "r.tab", "r.mode", "r.zst", "r.ust", "r.out"]

/-- The scratch buffers of ring elements (zero in the encoding). -/
def scratchKB : List KB :=
  [.Acur, .Ak, .Ar, .Cm, .Gc, .Gt, .Mid, .R, .Rp, .Rr, .Tx, .VA, .VC, .VG, .VM, .VY, .Vr, .aG, .ck,
   .coef, .dz, .g2, .gk, .key, .key2, .mj, .mu, .mu2, .r1, .sB, .sv, .tA, .tR, .tT, .tg, .tg2,
   .up, .uu, .yk, .yk2, .zk]

/-! ### The parts -/

/-- The contents after `keyHead`, as `HeadSpec` gives them (and the later parts keep them). -/
def HeadOut (C : Consts) (F : String → List ℕ) (σ : KB → ℕ → Rg C.D)
    (mpk : MPKt C.D C.κ) (ct : CTt C.D C.κ) (x : Pos C.κ → ℕ)
    (zr : PrI (setting C.D) (Pos C.κ) → Wb C.D → Bool) (Fb : BP (Pos C.κ)) : Prop :=
  (KFits C F) ∧
  (KRep C F σ) ∧
  (ListAt C.D (σ .mpk) (mpkList mpk)) ∧
  (ListAt C.D (σ .ct) (ctList ct)) ∧
  (ZmAt C.D C.κ (σ .Zm) zr) ∧
  (σ .one 0 = 1) ∧
  (σ .e10 0 = 1 ∧ σ .e10 1 = 0) ∧
  (σ .e01 0 = 0 ∧ σ .e01 1 = 1) ∧
  (∀ q < C2 C.D, σ .g0 q = g0F C.D q) ∧
  (ZeroAt C.D (σ .zero) (KB.zero.len C.D C.κ)) ∧
  (∀ b ∈ scratchKB, ZeroAt C.D (σ b) (b.len C.D C.κ)) ∧
  (F "r.zbit" = [0]) ∧
  (F "r.ans" = List.replicate C.Lans 0) ∧
  (F "r.vok" = [1]) ∧
  (Fb.T = C.κ) ∧
  (∀ i < C.κ, (Fb.read i : ℕ) = i) ∧
  (∀ i < C.κ, ∀ u < 2 ^ C.D.b, Fb.table i u < 2 ^ C.D.b) ∧
  (F "r.tab" = tabL C.S C.κ Fb) ∧
  (F "r.mode" = modeL C.κ) ∧
  (F "r.zst" = (List.range (C.κ + 1)).map (Fb.state x)) ∧
  (F "r.ust" = (List.range C.κ).map fun i => Fb.state x i + Fb.w * x (Fb.read i))

section HeadOutFields

variable {C : Consts} {F : String → List ℕ} {σ : KB → ℕ → Rg C.D} {mpk_ : MPKt C.D C.κ} {ct_ : CTt C.D C.κ}
    {x : Pos C.κ → ℕ} {zr : PrI (setting C.D) (Pos C.κ) → Wb C.D → Bool} {Fb : BP (Pos C.κ)}
    (h : HeadOut C F σ mpk_ ct_ x zr Fb)
include h

theorem HeadOut.fits : KFits C F := h.1
theorem HeadOut.rep : KRep C F σ := h.2.1
theorem HeadOut.mpk : ListAt C.D (σ .mpk) (mpkList mpk_) := h.2.2.1
theorem HeadOut.ct : ListAt C.D (σ .ct) (ctList ct_) := h.2.2.2.1
theorem HeadOut.zm : ZmAt C.D C.κ (σ .Zm) zr := h.2.2.2.2.1
theorem HeadOut.one : σ .one 0 = 1 := h.2.2.2.2.2.1
theorem HeadOut.e10 : σ .e10 0 = 1 ∧ σ .e10 1 = 0 := h.2.2.2.2.2.2.1
theorem HeadOut.e01 : σ .e01 0 = 0 ∧ σ .e01 1 = 1 := h.2.2.2.2.2.2.2.1
theorem HeadOut.g0 : ∀ q < C2 C.D, σ .g0 q = g0F C.D q := h.2.2.2.2.2.2.2.2.1
theorem HeadOut.zero : ZeroAt C.D (σ .zero) (KB.zero.len C.D C.κ) := h.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.scratch : ∀ b ∈ scratchKB, ZeroAt C.D (σ b) (b.len C.D C.κ) := h.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.zbit : F "r.zbit" = [0] := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.ans : F "r.ans" = List.replicate C.Lans 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.vok : F "r.vok" = [1] := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.T : Fb.T = C.κ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.read : ∀ i < C.κ, (Fb.read i : ℕ) = i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.tabLt : ∀ i < C.κ, ∀ u < 2 ^ C.D.b, Fb.table i u < 2 ^ C.D.b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.tab : F "r.tab" = tabL C.S C.κ Fb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.mode : F "r.mode" = modeL C.κ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.zst : F "r.zst" = (List.range (C.κ + 1)).map (Fb.state x) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeadOut.ust : F "r.ust" = (List.range C.κ).map fun i => Fb.state x i + Fb.w * x (Fb.read i) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end HeadOutFields

/-- The constants with the width `S` and the index `t + 1`. -/
abbrev Cst (S t L W : ℕ) : Consts := ⟨S, t + 1, L, W⟩

/-- **The head**: on the encoding of a good state with a selected secret `σ = (x, cs)` and the
query word of a predicate `C` that does not authorize `x`, `keyHead` ends with the contents of
`HeadOut` for the view of `σ`, the programming bits `zrOf cs`, the attribute `x` and the branching
program `bp C`, and changes only the buffers `headNames`. -/
def HeadSpec (S : ℕ) (hS : 0 < S) : Prop :=
  ∀ (t L W : ℕ) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst (Cst S t L W).D) (il : ℕ) (env : String → ℕ) (st : St (t + 1))
    (s : Store) (σ : Growing.Attribute (t + 1) × List Bool) (Cd : (PC S (t + 1) hS).Desc),
    WideEnough (Cst S t L W) → Good (Cst S t L W) st → st.sec = some σ →
    (PC S (t + 1) hS).eval Cd σ.1 = false → (SigabaNeo.DSL.bits Cd).length ≤ L →
    ∃ (G : String → List ℕ) (σ0 : KB → ℕ → Rg (Cst S t L W).D),
      Node.runAll (rcircuit (Cst S t L W) A kA a) kA HB (keyHead (Cst S t L W)) env
          (Eg (Cst S t L W) (qk (Cst S t L W) (fE (Cst S t L W) inst il st)
            (SigabaNeo.DSL.bits Cd)) ++ s.prefixed ap) =
        pure (Eg (Cst S t L W) G ++ s.prefixed ap) ∧
      (∀ x, x ∉ headNames → G x = qk (Cst S t L W) (fE (Cst S t L W) inst il st)
        (SigabaNeo.DSL.bits Cd) x) ∧
      HeadOut (Cst S t L W) G σ0 (view S (t + 1) inst σ).1 (view S (t + 1) inst σ).2
        (Predicate.attr σ.1) (zrOf S (t + 1) σ.2) (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S t))

/-- **The simulated evaluation**: from the contents of `HeadOut`, the first three nodes of
`keyMid` leave `Acur = A_F = EvalPK(F, mpk)` and `R = R̂_F = simKey mpk F ct x (progOf zr)`,
and change only the buffers `simW`. -/
def SimLoopSpec : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (F : String → List ℕ) (σ : KB → ℕ → Rg C.D) (mpk : MPKt C.D C.κ) (ct : CTt C.D C.κ)
    (x : Pos C.κ → ℕ) (zr : PrI (setting C.D) (Pos C.κ) → Wb C.D → Bool) (Fb : BP (Pos C.κ)),
    1 ≤ C.κ → HeadOut C F σ mpk ct x zr Fb →
    ∃ (F' : String → List ℕ) (σ' : KB → ℕ → Rg C.D),
      Node.runAll (rcircuit C A kA a) kA HB (simSeg C) env (Eg C F ++ s.prefixed ap) =
        pure (Eg C F' ++ s.prefixed ap) ∧
      KFits C F' ∧ KRep C F' σ' ∧ (∀ x', x' ∉ simW.map KB.name → F' x' = F x') ∧
      MatAtK C.D (σ' .Acur) 0 (keyPK (helperMap C.D) mpk Fb) ∧
      SimAt C.D (σ' .R) 0 (simKey (helperMap C.D) mpk Fb ct x (progOf zr))

/-- **The matrices `V_j`**: from `R = R̂` (and `Vr`, `Gt` zero), the next three nodes of `keyMid`
leave in the blocks `j < W` of `Vr` the matrices `V_j = vRounds … b j`, and change only the
buffers `vW`. -/
def VLoopSpec : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (F : String → List ℕ) (σ : KB → ℕ → Rg C.D) (mpk : MPKt C.D C.κ)
    (Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)) (AF : Matrix (Fin 2) (Col (setting C.D).τ) (Rg C.D)),
    1 ≤ C.κ → KFits C F → KRep C F σ → ListAt C.D (σ .mpk) (mpkList mpk) → σ .one 0 = 1 →
    SimAt C.D (σ .R) 0 Rh → ZeroAt C.D (σ .Vr) (KB.Vr.len C.D C.κ) →
    ZeroAt C.D (σ .Gt) (KB.Gt.len C.D C.κ) →
    ∃ (F' : String → List ℕ) (σ' : KB → ℕ → Rg C.D),
      Node.runAll (rcircuit C A kA a) kA HB (vSeg C) env (Eg C F ++ s.prefixed ap) =
        pure (Eg C F' ++ s.prefixed ap) ∧
      KFits C F' ∧ KRep C F' σ' ∧ (∀ x', x' ∉ vW.map KB.name → F' x' = F x') ∧
      ∀ j < 2 ^ C.D.b, VAt C.D (σ' .Vr) (j * nV C.D)
        (vRounds (helperMap C.D) (h1Of mpk) AF Rh (setting C.D).b le_rfl j)

/-- **The box rejection**: from `Acur = A_F`, the `V_j` of `R̂` in `Vr` (and the buffers the
segment accumulates into zero), the rest of `keyMid` draws the box coins and leaves in `ans` the
secret key word of one try of box rejection with the simulated trapdoor `simTrap R̂`
(`keyTryR`) at the proposal of the coins, and changes only the buffers `trapNames`. -/
def TrapSpec : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (F : String → List ℕ) (σ : KB → ℕ → Rg C.D) (mpk : MPKt C.D C.κ) (Fb : BP (Pos C.κ))
    (Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)),
    1 ≤ C.κ → KFits C F → KRep C F σ → ListAt C.D (σ .mpk) (mpkList mpk) →
    (∀ q < C2 C.D, σ .g0 q = g0F C.D q) →
    MatAtK C.D (σ .Acur) 0 (keyPK (helperMap C.D) mpk Fb) →
    (∀ j < 2 ^ C.D.b, VAt C.D (σ .Vr) (j * nV C.D)
      (vRounds (helperMap C.D) (h1Of mpk) (keyPK (helperMap C.D) mpk Fb) Rh (setting C.D).b le_rfl j)) →
    ZeroAt C.D (σ .key) (KC C.D) → ZeroAt C.D (σ .key2) (KC C.D) → ZeroAt C.D (σ .Tx) (nLp C.D) →
    ZeroAt C.D (σ .tg) (2 ^ C.D.b) → ZeroAt C.D (σ .up) (C2 C.D) →
    F "r.ans" = List.replicate C.Lans 0 →
    ∃ G : List Bool → String → List ℕ,
      (Node.runAll (rcircuit C A kA a) kA HB (trapSeg C) env (Eg C F ++ s.prefixed ap)).run =
        (coins (keyCoins C.S C.κ)).map (fun cs => some (Eg C (G cs) ++ s.prefixed ap)) ∧
      ∀ cs, KFits C (G cs) ∧ (∀ x', x' ∉ trapNames → G cs x' = F x') ∧
        G cs "r.ans" = fit C.Lans (bitsToNats (skWord C.D mpk (keyOfOutput
          (keyTryR C.S C.κ mpk Fb Rh (proposal C.S C.κ (boxBits C.S C.κ) cs)))))

/-- **The end**: with `vok = 1` and the answer word `ans` of `Lsk` bits in `ans`, and every other
buffer as in the encoding except the scratch buffers `clear1` zeroes, `keyEnd` and `clear1` leave
`withAns` of the encoding. -/
def ClearSpec : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (inst : Bridge.CInst C.D) (il : ℕ)
    (env : String → ℕ) (st : St C.κ) (s : Store) (G : String → List ℕ) (ans : List Bool),
    WideEnough C → Good C st → KFits C G → G "r.vok" = [1] → ans.length = C.Lsk →
    G "r.ans" = fit C.Lans (bitsToNats ans) →
    (∀ x, x ∉ kclrL → x ≠ "r.ans" → x ≠ "r.al" → G x = fE C inst il st x) →
    Node.runAll (rcircuit C A kA a) kA HB (Oracle.keyEnd ++ [clear1 C]) env (Eg C G ++ s.prefixed ap) =
      pure (withAns C ans (encS C inst il st s))

/-! ### The assembly -/

section Assembly

variable {C : Consts}

/-- Patch the ring elements of the buffers a segment does not write with the old ones. -/
def patch (ws : List KB) (σ' σ : KB → ℕ → Rg C.D) : KB → ℕ → Rg C.D :=
  fun b => if b ∈ ws then σ' b else σ b

theorem krep_patch {F F' : String → List ℕ} {σ σ' : KB → ℕ → Rg C.D} {ws : List KB}
    (h : KRep C F σ) (h' : KRep C F' σ') (hk : ∀ x, x ∉ ws.map KB.name → F' x = F x) :
    KRep C F' (patch ws σ' σ) := by
  intro b
  unfold patch
  by_cases hb : b ∈ ws
  · rw [if_pos hb]; exact h' b
  · rw [if_neg hb, hk _ (fun hm => hb (by
      obtain ⟨b', hb', e⟩ := List.mem_map.mp hm
      rwa [KB.name_inj e] at hb'))]
    exact h b

theorem patch_of_not_mem {ws : List KB} {σ' σ : KB → ℕ → Rg C.D} {b : KB} (hb : b ∉ ws) :
    patch ws σ' σ b = σ b := if_neg hb

theorem patch_of_mem {ws : List KB} {σ' σ : KB → ℕ → Rg C.D} {b : KB} (hb : b ∈ ws) :
    patch ws σ' σ b = σ' b := if_pos hb

/-- A computation of `NB` whose outcomes are `some (g c)` for `c` drawn from `μ`, then a
deterministic continuation. -/
theorem run_bind_map {α β γ : Type} (μ : PMF γ) (g : γ → α) (h : γ → β) (x : NB α)
    (f : α → NB β) (hx : x.run = μ.map (fun c => some (g c))) (hf : ∀ c, f (g c) = pure (h c)) :
    (x >>= f).run = μ.map (fun c => some (h c)) := by
  rw [SigabaNeo.Circuit.Ports.runB_bind, hx, PMF.map, PMF.bind_bind, PMF.map]
  congr 1
  funext c
  simp only [Function.comp_apply, PMF.pure_bind]
  show (f (g c)).run = _
  rw [hf]
  rfl

/-- The names the segments write are cleared by `clear1`, except the answer. -/
theorem headNames_clr : ∀ y ∈ headNames, y ∈ kclrL := by decide +kernel

theorem simW_clr : ∀ y ∈ simW.map KB.name, y ∈ kclrL := by decide +kernel

theorem vW_clr : ∀ y ∈ vW.map KB.name, y ∈ kclrL := by decide +kernel

theorem trapNames_clr : ∀ y ∈ trapNames, y ∈ kclrL ∨ y = "r.ans" := by decide +kernel

theorem length_skWord_C (C : Consts) (m : MPKt C.D C.κ) (k : Keyt C.D) :
    (skWord C.D m k).length = C.Lsk := by
  rw [skWord, length_ringsWord, List.length_append, length_mpkList, length_keyList]
  simp only [Consts.Lsk, oenv_Lsk, oenv_Lmpk, oenv_RB, oenv_KC, oenv_kL, oenv_kE, oenv_P,
    oenv_od, oenv_oAaut, oenv_oAin, oenv_oA0, oenv_oa, oenv_oH, oenv_BC, oenv_J2, oenv_M4,
    oenv_C2, oenv_AD, oenv_W, oenv_N_eq, oenv_K_eq, oenv_mb_eq, oenv_b_eq, nMPK, nKey]
  ring

end Assembly

variable (S : ℕ) (hS : 0 < S)

/-- **`KeyRun` from the five parts.** -/
theorem keyRun_of_parts (hH : HeadSpec S hS) (hSim : SimLoopSpec) (hV : VLoopSpec)
    (hT : TrapSpec) (hCl : ClearSpec) : KeyRun S hS := by
  intro C hC A kA a inst il env st s σ Cd hκ hW hG hσ hF hL
  obtain ⟨S', κ', L', W'⟩ := C
  simp only at hC hκ
  subst hC
  obtain ⟨t, rfl⟩ : ∃ t, κ' = t + 1 := ⟨κ' - 1, by omega⟩
  rw [encS_eq, withQuery_Eg]
  obtain ⟨G0, σ0, e0, k0, ho⟩ := hH t L' W' A kA a inst il env st s σ Cd hW hG hσ hF hL
  obtain ⟨G1, σ1, e1, f1, r1, k1, hA1, hR1⟩ :=
    hSim (Cst S' t L' W') A kA a s env G0 σ0 _ _ _ _ _ hκ ho
  have r1' := krep_patch (HeadOut.rep ho) r1 k1
  set τ1 := patch simW σ1 σ0 with hτ1
  obtain ⟨G2, σ2, e2, f2, r2, k2, hV2⟩ :=
    hV (Cst S' t L' W') A kA a s env G1 τ1 (view S' (t + 1) inst σ).1
      (simKey (helperMap (Cst S' t L' W').D) (view S' (t + 1) inst σ).1
        (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t)) (view S' (t + 1) inst σ).2
        (Predicate.attr σ.1) (progOf (zrOf S' (t + 1) σ.2)))
      (keyPK (helperMap (Cst S' t L' W').D) (view S' (t + 1) inst σ).1
        (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t)))
      hκ f1 r1'
      (by rw [hτ1, patch_of_not_mem (by decide)]; exact (HeadOut.mpk ho))
      (by rw [hτ1, patch_of_not_mem (by decide)]; exact (HeadOut.one ho))
      (by rw [hτ1, patch_of_mem (by decide)]; exact hR1)
      (by rw [hτ1, patch_of_not_mem (by decide)]; exact (HeadOut.scratch ho) .Vr (by decide))
      (by rw [hτ1, patch_of_not_mem (by decide)]; exact (HeadOut.scratch ho) .Gt (by decide))
  have r2' := krep_patch r1' r2 k2
  set τ2 := patch vW σ2 τ1 with hτ2
  have hp2 : ∀ b, b ∉ vW → b ∉ simW → τ2 b = σ0 b := fun b h1 h2 => by
    rw [hτ2, patch_of_not_mem h1, hτ1, patch_of_not_mem h2]
  obtain ⟨G3, e3, h3⟩ :=
    hT (Cst S' t L' W') A kA a s env G2 τ2 (view S' (t + 1) inst σ).1
      (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t))
      (simKey (helperMap (Cst S' t L' W').D) (view S' (t + 1) inst σ).1
        (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t)) (view S' (t + 1) inst σ).2
        (Predicate.attr σ.1) (progOf (zrOf S' (t + 1) σ.2)))
      hκ f2 r2'
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.mpk ho))
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.g0 ho))
      (by rw [hτ2, patch_of_not_mem (by decide), hτ1, patch_of_mem (by decide)]; exact hA1)
      (by rw [hτ2, patch_of_mem (by decide)]; exact hV2)
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.scratch ho) .key (by decide))
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.scratch ho) .key2 (by decide))
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.scratch ho) .Tx (by decide))
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.scratch ho) .tg (by decide))
      (by rw [hp2 _ (by decide) (by decide)]; exact (HeadOut.scratch ho) .up (by decide))
      (by rw [k2 _ (by decide), k1 _ (by decide)]; exact (HeadOut.ans ho))
  -- the whole run
  have hseq : ∀ (n : Node) (L : List Node) (s0 : Store),
      Node.run (rcircuit (Cst S' t L' W') A kA a) kA HB (.seq [.seq L, n]) env s0 =
        Node.runAll (rcircuit (Cst S' t L' W') A kA a) kA HB (L ++ [n]) env s0 := by
    intro n L s0
    simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, Node.runAll_append, bind_pure]
  rw [ownNode_key, hseq, keyMid_split, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc, Node.runAll_append, e0, pure_bind, Node.runAll_append, e1, pure_bind,
    Node.runAll_append, e2, pure_bind, Node.runAll_append]
  set ansF : List Bool → List Bool := fun cs => skWord (Cst S' t L' W').D (view S' (t + 1) inst σ).1
    (keyOfOutput (keyTryR S' (t + 1) (view S' (t + 1) inst σ).1
      (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t))
      (simKey (helperMap (Cst S' t L' W').D) (view S' (t + 1) inst σ).1
        (Predicate.bp hS (Cd : LayeredProgram (Symbol w8) S' t)) (view S' (t + 1) inst σ).2
        (Predicate.attr σ.1) (progOf (zrOf S' (t + 1) σ.2)))
      (proposal S' (t + 1) (boxBits S' (t + 1)) cs))) with hansF
  have hend : ∀ cs, Node.runAll (rcircuit (Cst S' t L' W') A kA a) kA HB
      (Oracle.keyEnd ++ [clear1 (Cst S' t L' W')]) env (Eg (Cst S' t L' W') (G3 cs) ++ s.prefixed ap) =
      pure (withAns (Cst S' t L' W') (ansF cs) (encS (Cst S' t L' W') inst il st s)) := by
    intro cs
    obtain ⟨g1, g2, g3⟩ := h3 cs
    refine hCl (Cst S' t L' W') A kA a inst il env st s (G3 cs) _ hW hG g1 ?_
      (length_skWord_C _ _ _) g3 ?_
    · rw [g2 _ (by decide), k2 _ (by decide), k1 _ (by decide)]; exact (HeadOut.vok ho)
    · intro x hx1 hx2 hx3
      have n3 : x ∉ trapNames := fun h => by
        rcases trapNames_clr x h with h' | h'
        · exact hx1 h'
        · exact hx2 h'
      have n2 : x ∉ vW.map KB.name := fun h => hx1 (vW_clr x h)
      have n1 : x ∉ simW.map KB.name := fun h => hx1 (simW_clr x h)
      have n0 : x ∉ headNames := fun h => hx1 (headNames_clr x h)
      rw [g2 x n3, k2 x n2, k1 x n1, k0 x n0]
      have hq1 : x ≠ "r.ql" := fun h => hx1 (h ▸ (by decide +kernel))
      have hq2 : x ≠ "r.q" := fun h => hx1 (h ▸ (by decide +kernel))
      simp only [qk, Function.update_of_ne hq1, Function.update_of_ne hq2]
  rw [run_bind_map _ _ _ _ _ e3 hend]
  dsimp only
  refine Eq.trans ?_ (keyCoinLaw_map S' hS t _ _ _ _ Cd _)
  rw [encS_eq]

/-- **The key law of the reduction, from the five parts.** -/
theorem keyLaw_of_parts (hH : HeadSpec Sw Growing.width_pos) (hSim : SimLoopSpec)
    (hV : VLoopSpec) (hT : TrapSpec) (hCl : ClearSpec) :
    KeyLaw Sw Growing.width_pos Hide.keyWI :=
  keyLaw_of_keyRun (keyRun_of_parts Sw Growing.width_pos hH hSim hV hT hCl)

end AdvancedCryptography.ExpLUT.Red.Key

end
