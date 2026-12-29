import PE.ExpLUT.PackedRow
import PE.ExpLUT.GameHybrid
import PE.ExpLUT.SimKeys

/-!
# Adaptive games with packed digit encodings

The private game state may sample the discarded coordinates. The challenger
sends only the lower slices, and computes the key law on the reconstructed
public key. This lifts a packed implementation's word laws to the generic
adaptive experiment, with no extra statistical loss.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.PublicRow
open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]


def pair (v : MPK S Wb J Pos × MSK S Wb J Pos) :
    Public S Wb J Pos × Private S Wb J Pos := (pack v.1, secret v.2)

section Key

variable (Big Small : Finset (PIdx Wb J S.τ S.E.W → R)) (hBig : Big.Nonempty)
  (dec : (Fin S.E.W → R) → ZIdx S.τ S.E.W → R) (M : HelperMap S J)

omit [Nonempty Wb] in
/-- The setup trapdoor continues to work on the reconstructed key. -/
theorem real_key (hdec : ∀ y, gadZ (dec y) = y) {χT : PMF R}
    {v : MPK S Wb J Pos × MSK S Wb J Pos} (hv : v ∈ (setupLaw S Wb J Pos χT).support) (F : BP Pos)
    (hcov : ∀ x ∈ Small, ∀ y, x + realTrap v.2.T (dec y) ∈ Big) :
    keyGenLaw Big Small hBig dec M (expandSecret M (secret v.2)) F =
      (idealKeyLaw Big Small hBig dec M (expand M (pack v.1)) F).map keyOfOutput := by
  obtain ⟨hm, hT, -⟩ := mem_support_setupLaw hv
  have ht : TrapOK (expand M (pack v.1)) v.2.T := hT
  simp only [keyGenLaw, expandSecret, secret, hm]
  rw [keyLaw_eq_ideal Big Small hBig dec hdec M _ F _ (realTrap_good M _ F v.2.T ht) hcov]

omit [Nonempty Wb] [Fintype R] [DecidableEq Wb] [Fintype Pos] [DecidableEq Pos] in
/-- The equality for an unauthorized key query includes rejection. -/
theorem simulated_key (hdec : ∀ y, gadZ (dec y) = y) (h8 : Lemma8 S) (F : BP Pos)
    (hF : F.WF S.E.W) {p : MPK S Wb J Pos} {c : Ciphertext S Wb J Pos}
    {x : Pos → ℕ} (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 1) {P : Prog S Wb J Pos}
    (hp : Programmed M F.w p c x P)
    (hcov : ∀ x' ∈ Small, ∀ y, x' + simTrap M (expand M (pack p)) F
      (simKey M (expand M (pack p)) F (restore (data c)) x (witness P)) (dec y) ∈ Big) :
    keyLaw Big Small hBig dec M (expand M (pack p)) F
      (simTrap M (expand M (pack p)) F
        (simKey M (expand M (pack p)) F (restore (data c)) x (witness P))) =
      idealKeyLaw Big Small hBig dec M (expand M (pack p)) F := by
  rw [expand_pack, restore_data] at hcov ⊢
  have hs := simulation h8 M F hF hx hp
  rw [hFx, Nat.cast_one] at hs
  exact keyLaw_sim_eq_ideal M Big Small hBig dec hdec _ F hs hcov

end Key

variable (U : Universe) (P : FunctionClass U.Attr Bool) (pw : Bits)
  (encMPK : Public S Wb J Pos → Bits) (encCT : Payload S Wb J Pos → Bits)
  (setupW : PMF (MPK S Wb J Pos × MSK S Wb J Pos)) (keyW : Public S Wb J Pos → P.Desc → PMF Bits)
  (simW : MPK S Wb J Pos → PMF (Ciphertext S Wb J Pos))
  (M : HelperMap S J) (w : ℕ) (half : R) (χs χ χfl : PMF R) (attrOf : U.Attr → Pos → ℕ)
  (msgOf : U.Msg → R)

def encPacked (p : Public S Wb J Pos) (x : U.Attr) (μ : U.Msg) : PMF (Payload S Wb J Pos) :=
  ((encCoinsLaw S Wb J Pos χs χ χfl).map randomness).map
    (send M w half p (attrOf x) (msgOf μ))

variable {U P pw encMPK encCT setupW keyW simW M w half χs χ χfl attrOf msgOf}

omit [Nonempty Wb] [DecidableEq Wb] [DecidableEq J] [DecidableEq Pos] [DecidableEq R] in
theorem encPacked_eq (p : MPK S Wb J Pos) (x : U.Attr) (μ : U.Msg) :
    encPacked U M w half χs χ χfl attrOf msgOf (pack p) x μ =
      (encX U M w half χs χ χfl attrOf msgOf p x μ).map data := by
  rw [encPacked, encX, encLaw, PMF.map_comp, PMF.map_comp]
  rfl

variable {simP : Public S Wb J Pos → PMF (Payload S Wb J Pos)}

omit [Nonempty Wb] [DecidableEq Wb] [DecidableEq J] [DecidableEq Pos] [DecidableEq R] in
/-- Factor the laws of a packed implementation through a private extension
of the sampled coins. The extended coordinates never appear in an answer. -/
theorem lift_laws {impl : AImpl} {Sim : Program} {encMSK : Private S Wb J Pos → Bits}
    (hsim : ∀ p, simP (pack p) = (simW p).map data)
    (hL : Laws U P impl Sim pw encMPK encMSK encCT (setupW.map pair) keyW
      (encPacked U M w half χs χ χfl attrOf msgOf) simP) :
    Laws U P impl Sim pw (encMPK ∘ pack) (encMSK ∘ secret) (encCT ∘ data) setupW
      (keyW ∘ pack) (encX U M w half χs χ χfl attrOf msgOf) simW where
  setup := by rw [hL.setup, PMF.map_comp]; rfl
  keyGen v hv C := hL.keyGen (pair v) (by rw [_root_.PMF.support_map]; exact Set.mem_image_of_mem _ hv) C
  enc v hv x μ := by
    have he := hL.enc (pair v) (by rw [_root_.PMF.support_map]; exact Set.mem_image_of_mem _ hv) x μ
    simp only [pair, encPacked_eq, PMF.map_comp] at he
    exact he
  sim v hv := by
    have he := hL.sim (pair v) (by rw [_root_.PMF.support_map]; exact Set.mem_image_of_mem _ hv)
    simp only [pair, hsim, PMF.map_comp] at he
    exact he

/-- An adaptive game bound for programs with packed word laws.
Neither the statistical loss nor the instance count increases. -/
theorem packed_advantage {impl : AImpl} {Sim : Program} {encMSK : Private S Wb J Pos → Bits} {E : Ext}
    (hsim : ∀ p, simP (pack p) = (simW p).map data)
    (hL : Laws U P impl Sim pw encMPK encMSK encCT (setupW.map pair) keyW
      (encPacked U M w half χs χ χfl attrOf msgOf) simP)
    (hE : E.advOps = 0) {A : Program 3} (hA : DistAdmissible (ahGame U P impl Sim pw) pw A E)
    {εS εU εfl εR : ℝ≥0∞} (hS : CloseTo setupW setup0 εS)
    (hU : ∀ mpk, CloseTo (simW mpk) (ctU S Wb J Pos) εU)
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl)
    {V' : U.Attr → CircInst S Wb J → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)}
    (hR : ∀ x inst, CloseTo (red M w χfl (attrOf x) inst) (V' x inst) εR)
    (hfin : statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl ≠ ⊤) :
    |advantage (ahGame U P impl Sim pw) pw A E| ≤
      (statLoss (S := S) (Wb := Wb) (Pos := Pos) (εS + εR) εU εfl).toReal +
        |prob (onInst U P pw (encMPK ∘ pack) (encCT ∘ data) (keyW ∘ pack) half msgOf A (circReal S Wb J M χs χ) V')
            (guessOf U) -
          prob (onInst U P pw (encMPK ∘ pack) (encCT ∘ data) (keyW ∘ pack) half msgOf A (circUnif S Wb J) V') (guessOf U)| := by
  exact advantage_le (lift_laws hsim hL) hE hA hS hU hflood hR hfin

end AdvancedCryptography.ExpLUT.PublicRow
