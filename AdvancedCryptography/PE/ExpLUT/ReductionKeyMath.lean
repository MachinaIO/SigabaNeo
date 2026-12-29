import PE.ExpLUT.ReductionGoals
import PE.ExpLUT.HidingLaws
import PE.ExpLUT.HidingCoins

/-!
# The key law of the reduction: the mathematical half

The own algorithm `key` of the reduction (`PE.ExpLUT.ReductionOwn`) draws one key proposal `p`
from fair coins (`SampleBox`, coordinates in the order `piL`, `proposal`) and computes one try of
box rejection with the simulated trapdoor `T_sim = simTrap (simKey …)` of the view (`keyTry`).
This file shows that the law of the resulting secret key word is the experiment's key law `keyWI`
for every unauthorized predicate:

* `simTrap_shift`: the shifts of `T_sim` are within `2^{shiftBits}` (`rowBnd_simTrap`,
  `matBnd_simKey` for binary programming, `sim_shift_le`), so the boxes cover them
  (`Bounds.covered`);
* `coins_map_proposal`: the proposal read from `|PI| N B` fair coins is uniform on the big box;
* `keyCoinLaw`: the law of the key word the own code outputs, from its box coins;
  `keyCoinLaw_eq_keyWI`: it is `keyWI` on the view, for every unauthorized predicate
  (`redKeyLaw_eq_ideal`: Lemma 8, `F.WF`, coverage).

The remaining part of `KeyLaw` is the run of the circuit (`KeyRun`): the own code `key`, then
`clear1`, outputs the answer `keyCoinLaw` describes. `keyLaw_of_keyRun` gives
`KeyLaw Sw Growing.width_pos keyWI` from it.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim Samplers Arch Bounds
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

/-! ### The shifts of the simulated trapdoor -/

section Shift

variable (S κ : ℕ)

/-- **The shifts of `T_sim` are short**: for binary programming and a program of at most `κ`
steps, every entry of `T_sim (dec y)` has norm at most `2^{shiftBits}`. -/
theorem simTrap_shift (mpk : MPKt (dims S κ) κ) (ct : CTt (dims S κ) κ) (F : BP (Pos κ))
    (hT : F.T ≤ κ) (x : Pos κ → ℕ) (zr : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) :
    ∀ y p, cnorm (simTrap (helperMap (dims S κ)) mpk F
      (simKey (helperMap (dims S κ)) mpk F ct x (progOf zr)) (dec S κ y) p) ≤
        2 ^ shiftBits S κ := by
  intro y p
  have h1 := cnorm_one_le (dims S κ)
  have hD := two_le_gfac (dims S κ)
  have hR := matBnd_simKey (N := normD (dims S κ)) (helperMap (dims S κ)) h1 (by omega) mpk F ct
    x (progBnd_progOf (normD (dims S κ)) h1 zr)
  have h := rowBnd_simTrap (N := normD (dims S κ)) (helperMap (dims S κ)) h1 (by omega) mpk F hR
    (dec S κ y) p
  rw [normD_nrm] at h
  refine h.trans (le_trans ?_ (sim_shift_le S κ hT))
  set B := (stepBound (setting (dims S κ)) 1 1 1)^[F.T] 1
  have hv := vBound_iterate_le (S := setting (dims S κ)) hD (max B 1) (setting (dims S κ)).b
  have hm : max B 1 + 1 ≤ B + 2 := by omega
  have hle : (vBound (setting (dims S κ)))^[(setting (dims S κ)).b] (max B 1) ≤
      (setting (dims S κ)).gfac ^ (setting (dims S κ)).b * (B + 2) :=
    le_trans (by omega) (hv.trans (Nat.mul_le_mul_left _ hm))
  have := Nat.mul_le_mul_left ((setting (dims S κ)).E.W * (setting (dims S κ)).τ)
    (Nat.mul_le_mul_left (setting (dims S κ)).E.n hle)
  simpa [mul_assoc] using this

end Shift

/-! ### The proposal from fair coins -/

section Proposal

variable (S κ : ℕ)

/-- `l` lists every element once: an element goes to its index (with the `BEq` of the decidable
equality, as `famOf` reads it). -/
def enumEquivD {ι : Type} [DecidableEq ι] (l : List ι) (h : Hide.Enum l) : ι ≃ Fin l.length :=
  @Hide.enumEquiv ι instBEqOfDecidableEq _ l h

theorem enumEquivD_val {ι : Type} [DecidableEq ι] (l : List ι) (h : Hide.Enum l) (i : ι) :
    (enumEquivD l h i : ℕ) = @List.idxOf _ instBEqOfDecidableEq i l := rfl

theorem enum_piL (D : Dims) : Hide.Enum (piL D) := by
  have h1 := Hide.enum_prodL (Hide.enum_fins (setting D).E.W) (Hide.enum_fins D.mb)
  have h2 := Hide.enum_prodL (Hide.enum_fins (setting D).E.W)
    (Hide.enum_prodL (Hide.enum_jhs D) (Hide.enum_cols (setting D).τ))
  have h3 := Hide.enum_cols (setting D).τ
  have h := Hide.enum_sum h1 (Hide.enum_sum h2 h3)
  have e : piL D = (prodL (fins (setting D).E.W) (fins D.mb)).map Sum.inl ++
      ((prodL (fins (setting D).E.W) (prodL (jhs D) (cols (setting D).τ))).map Sum.inl ++
        (cols (setting D).τ).map Sum.inr).map Sum.inr := by
    simp only [piL, List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [e]
  exact h

/-- The enumeration of the coefficients of the short coordinates read by `proposal`: coefficient
`j` of coordinate `p` is the block `idx p · N + j`. -/
def propEquiv (D : Dims) : PI D × Fin D.N ≃ Fin ((piL D).length * D.N) :=
  (Equiv.prodCongr (enumEquivD (piL D) (enum_piL D)) (Equiv.refl _)).trans finProdFinEquiv

theorem propEquiv_val (D : Dims) (p : PI D) (j : Fin D.N) :
    (propEquiv D (p, j) : ℕ) = j + D.N * @List.idxOf _ instBEqOfDecidableEq p (piL D) := by
  simp only [propEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    finProdFinEquiv_apply_val, enumEquivD_val]

theorem bit_blk (cs : List Bool) (o n m : ℕ) (hm : m < n) : bit (blk cs o n) m = bit cs (o + m) := by
  unfold bit blk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm,
    List.getElem?_drop]

/-- Coefficient `j` of entry `p` of a family of big-box ring elements read from consecutive blocks:
the block `idx p · N + j` of `B` coins. -/
theorem famOf_boxRing_coeff (D : Dims) {ι : Type} [DecidableEq ι] (l : List ι) (B : ℕ)
    (cs : List Bool) (p : ι) (j : Fin D.N) :
    (famOf l (D.N * B) (boxRing D B) cs p).coeffs j =
      boxCoef D B (block B cs (j + D.N * @List.idxOf _ instBEqOfDecidableEq p l)) := by
  simp only [famOf, boxRing, ringOf, Cslib.Negacyclic.coeffs_ofCoeffs]
  unfold block
  congr 2
  funext i
  have hj := j.isLt
  have hi := i.isLt
  have hlt : B * (j : ℕ) + i < D.N * B := by
    calc B * (j : ℕ) + i < B * j + B := by omega
      _ = B * (j + 1) := by ring
      _ ≤ B * D.N := Nat.mul_le_mul_left _ hj
      _ = D.N * B := Nat.mul_comm _ _
  rw [bit_blk _ _ _ _ hlt]
  congr 1
  set n := D.N
  set a := List.idxOf p l
  set jj := (j : ℕ)
  set ii := (i : ℕ)
  ring

/-- The family read from `|l| N B` coins is the family of big-box coefficients read through
`propEquiv`. -/
theorem famOf_boxRing_eq (D : Dims) (B : ℕ) (cs : List Bool) :
    famOf (piL D) (D.N * B) (boxRing D B) cs =
      famCoeffs.symm fun x => boxCoef D B (block B cs (propEquiv D x)) := by
  rw [Equiv.eq_symm_apply]
  funext x
  obtain ⟨p, j⟩ := x
  rw [famCoeffs_apply, famOf_boxRing_coeff, propEquiv_val]

/-- **The proposal is uniform on the big box.** -/
theorem coins_map_proposal :
    (coins ((piL (dims S κ)).length * (dims S κ).N * boxBits S κ)).map
        (proposal S κ (boxBits S κ)) =
      PMF.uniformOfFinset (Big S κ) (Big_nonempty S κ) := by
  unfold Samplers.Big
  rw [bigBox_coins (dims S κ) (boxBits S κ) (two_pow_boxBits_le_q S κ) (propEquiv (dims S κ))]
  exact congrArg (fun f => PMF.map f _) (funext fun cs => famOf_boxRing_eq (dims S κ) _ cs)

end Proposal

/-! ### The key law from the box coins -/

section Law

variable (S : ℕ) (hS : 0 < S)

/-- The number of box coins of one key try. -/
def keyCoins (κ : ℕ) : ℕ := (piL (dims S κ)).length * (dims S κ).N * boxBits S κ

/-- **The law of the key word the own code `key` outputs** for the view `(mpk, ct)`, the attribute
`x`, the programming `zr` and the predicate `F`: the public key word followed by the key of one
try of box rejection with the simulated trapdoor, from the box coins (the empty word at
`κ = 0`). -/
def keyCoinLaw : ∀ κ : ℕ, MPKt (dims S κ) κ → CTt (dims S κ) κ → (Pos κ → ℕ) →
    (PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) → (PC S κ hS).Desc → PMF (List Bool)
  | 0 => fun _ _ _ _ _ => PMF.pure []
  | t + 1 => fun mpk ct x zr F =>
      (((coins (keyCoins S (t + 1))).map fun cs => keyTry S (t + 1) mpk ct x zr
        (Predicate.bp hS (F : LayeredProgram (Symbol w8) S t))
        (proposal S (t + 1) (boxBits S (t + 1)) cs)).map keyOfOutput).map (skWord (dims S (t + 1)) mpk)

/-- The programming bits of the selection coins. -/
def zrOf (S κ : ℕ) (cs : List Bool) : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool :=
  (selView (dims S κ) κ (floodBits S κ) cs).2.2.2.2

/-- **One try with the simulated trapdoor of the view has the ideal law**, for every
unauthorized predicate. -/
theorem keyTry_law (t : ℕ) (inst : Bridge.CInst (dims S (t + 1)))
    (σ : Growing.Attribute (t + 1) × List Bool) (F : LayeredProgram (Symbol w8) S t)
    (hF : Growing.output hS (t + 1) F σ.1 = true) :
    (coins (keyCoins S (t + 1))).map (fun cs => keyTry S (t + 1) (view S (t + 1) inst σ).1
        (view S (t + 1) inst σ).2 (Predicate.attr σ.1) (zrOf S (t + 1) σ.2) (Predicate.bp hS F)
        (proposal S (t + 1) (boxBits S (t + 1)) cs)) =
      idealKeyLaw (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1)) (dec S (t + 1))
        (helperMap (dims S (t + 1))) (view S (t + 1) inst σ).1 (Predicate.bp hS F) := by
  have hcomp : (fun cs => keyTry S (t + 1) (view S (t + 1) inst σ).1 (view S (t + 1) inst σ).2
      (Predicate.attr σ.1) (zrOf S (t + 1) σ.2) (Predicate.bp hS F)
      (proposal S (t + 1) (boxBits S (t + 1)) cs)) =
      (keyTry S (t + 1) (view S (t + 1) inst σ).1 (view S (t + 1) inst σ).2
        (Predicate.attr σ.1) (zrOf S (t + 1) σ.2) (Predicate.bp hS F)) ∘
        proposal S (t + 1) (boxBits S (t + 1)) := rfl
  rw [hcomp, ← _root_.PMF.map_comp, keyCoins, coins_map_proposal]
  have hred := redKeyLaw_eq_ideal (Big S (t + 1)) (Small S (t + 1)) (Big_nonempty S (t + 1))
    (dec S (t + 1)) (helperMap (dims S (t + 1))) S (decK_gadZ (dims S (t + 1)))
    (lemma8D (dims S (t + 1))) (Predicate.bp hS F) (Predicate.bp_wf hS F) rfl
    (redPub inst (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).1
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.1
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.1)
    (Predicate.attr σ.1)
    (fun i => Predicate.attr_lt_nsym hS F σ.1 i) ((Predicate.eval_bp_eq_one_iff hS F σ.1).mpr hF)
    (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.2.2
    (redCore inst (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).1
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.1
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.1)
    (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.2.1
    (covered S (t + 1) _ (simTrap_shift S (t + 1) _ _ _ le_rfl _ _))
  refine Eq.trans ?_ (hred.trans rfl)
  have hv : view S (t + 1) inst σ = view2 (helperMap (dims S (t + 1))) S
      (redPub inst (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).1
        (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.1
        (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.1)
      (Predicate.attr σ.1) (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.2.2
      (redCore inst (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).1
        (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.1
        (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.1)
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.2.1 := rfl
  have hz : zrOf S (t + 1) σ.2 =
      (selView (dims S (t + 1)) (t + 1) (floodBits S (t + 1)) σ.2).2.2.2.2 := rfl
  rw [hv, hz]
  unfold redKeyLaw keyLaw boxSample
  refine congrArg (fun f => _root_.PMF.map f _) (funext fun p => ?_)
  unfold keyTry
  dsimp only

/-- **The own code's key law is the experiment's** (`keyWI`), for every unauthorized predicate. -/
theorem keyCoinLaw_eq_keyWI (t : ℕ) (inst : Bridge.CInst (Dk (t + 1)))
    (σ : Growing.Attribute (t + 1) × List Bool) (Cd : (Hide.PK (t + 1)).Desc)
    (hF : (Hide.PK (t + 1)).eval Cd σ.1 = false) :
    keyCoinLaw Sw Growing.width_pos (t + 1) (view Sw (t + 1) inst σ).1 (view Sw (t + 1) inst σ).2
        (Predicate.attr σ.1) (zrOf Sw (t + 1) σ.2) Cd =
      Hide.keyWI (t + 1) (view Sw (t + 1) inst σ).1 Cd := by
  have hout : Growing.output Growing.width_pos (t + 1) Cd σ.1 = true := by
    have : (!Growing.output Growing.width_pos (t + 1) Cd σ.1) = false := hF
    simpa using this
  have h := keyTry_law Sw Growing.width_pos t inst σ Cd hout
  simp only [keyCoinLaw, Hide.keyWI]
  rw [h]

end Law

/-! ### The run of the circuit -/

/-- **The run of the own code `key`** (the remaining part of `KeyLaw`): for a selected secret
`σ = (x, cs)` and the word of a predicate `C` that does not authorize `x`, the own algorithm `key`
followed by `clear1`, run on the encoding of the state with the query word in `r.q` and `r.ql`,
draws its box coins and leaves the encoding with the answer word of `keyCoinLaw` in `r.ans` and
`r.al`. -/
def KeyRun (S : ℕ) (hS : 0 < S) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (σ : Growing.Attribute C.κ × List Bool) (Cd : (PC S C.κ hS).Desc),
    1 ≤ C.κ → WideEnough C → Good C st → st.sec = some σ →
    (PC S C.κ hS).eval Cd σ.1 = false → (SigabaNeo.DSL.bits Cd).length ≤ C.L →
    (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
        (withQuery C (SigabaNeo.DSL.bits Cd) (encS C inst il st s))).run =
      (keyCoinLaw S hS C.κ (view S C.κ (hC ▸ inst) σ).1 (view S C.κ (hC ▸ inst) σ).2
          (Predicate.attr σ.1) (zrOf S C.κ σ.2) Cd).map fun ans =>
        some (withAns C ans (encS C inst il st s))

/-- **`KeyLaw` for the experiment's key law, from the run of the own code.** -/
theorem keyLaw_of_keyRun (h : KeyRun Sw Growing.width_pos) :
    KeyLaw Sw Growing.width_pos Hide.keyWI := by
  intro C hC A kA a inst il env st s σ Cd hκ hW hG hσ hF hL
  rw [h C hC A kA a inst il env st s σ Cd hκ hW hG hσ hF hL]
  congr 1
  obtain ⟨S', κ', L', W'⟩ := C
  simp only at hC hκ
  subst hC
  obtain ⟨t, rfl⟩ : ∃ t, κ' = t + 1 := ⟨κ' - 1, by omega⟩
  exact keyCoinLaw_eq_keyWI t inst σ Cd hF

end AdvancedCryptography.ExpLUT.Red

end
