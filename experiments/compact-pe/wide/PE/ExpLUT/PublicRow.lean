import PE.ExpLUT.SimBound
import PE.ExpLUT.CorrectBound

/-!
# Removing digit encodings of public rows

The top row of each input gadget ciphertext is public. The top row of the
automorphism gadget is also determined by the public key. For a public digit d
the matrix dG encodes d times the secret with ciphertext zero and error zero.
It also has an identically zero programming witness. Thus only the digit
encodings of the bottom row need to be sent. This module proves the algebra,
coefficient bounds and programming invariant for that change.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.PublicRow
open SigabaNeo.Lattices Matrix

variable {R : Type*} [CommRing R] {S : Setting R} {Wb J Pos : Type*}

theorem zero_encoding (s : Fin 2 → R) (d : R) :
    Encodes S s (d • S.G) (d • s) 0 0 := by
  rw [Encodes, Matrix.vecMul_smul, Matrix.smul_vecMul, sub_self, add_zero]

/-- Only the digit positions in the bottom row are materialized. -/
abbrev Position (τ : ℕ) := Col τ × Fin τ

theorem count (τ : ℕ) : Fintype.card (Position τ × Col τ) = 4 * τ ^ 3 := by
  simp only [Position, Col, Fintype.card_prod, Fintype.card_fin]
  ring

def fill {X : Type*} [Zero X] {τ : ℕ} (f : Dig τ → X) (d : Dig τ) : X :=
  if d.1 = 0 then 0 else f d

def matrices (u : Col S.τ → R) (f : Dig S.τ → Matrix (Fin 2) (Col S.τ) R)
    (d : Dig S.τ) : Matrix (Fin 2) (Col S.τ) R :=
  if d.1 = 0 then S.D.d (u d.2.1) d.2.2 • S.G else f d

/-- The top row of the helper does not depend on the encryption coins. -/
def top (M : HelperMap S J) (p : MPK S Wb J Pos) (t : Fin S.b) : Col S.τ → R :=
  S.E.σ (S.kf t) ∘ p.H (M.inv t) 0

theorem top_input (u v : Col S.τ → R) (d : Dig S.τ) (h : d.1 = 0) :
    digits S (cinMat u v) d = S.D.d (u d.2.1) d.2.2 := by
  rw [digits, h]
  rfl

theorem top_helper (M : HelperMap S J) (p : MPK S Wb J Pos) (t : Fin S.b)
    (v : J → Col S.τ → R) (d : Dig S.τ) (h : d.1 = 0) :
    digits S (autGC M p.H v t) d = S.D.d (top M p t d.2.1) d.2.2 := by
  simp [digits, h, autGC, gcAut, top]

/-- Reconstruction of the omitted public matrices only uses retained public data. -/
def key (M : HelperMap S J) (p : MPK S Wb J Pos) : MPK S Wb J Pos :=
  { p with
    Ain := fun t => matrices (S := S) (p.a t) (p.Ain t)
    Aaut := fun t => matrices (S := S) (top M p t) (p.Aaut t) }

def coins (r : EncCoins S Wb J Pos) : EncCoins S Wb J Pos :=
  { r with eaut := fun t => fill (r.eaut t), edin := fun t => fill (r.edin t) }

def ct (c : Ciphertext S Wb J Pos) : Ciphertext S Wb J Pos :=
  { c with caut := fun t => fill (c.caut t), cin := fun t => fill (c.cin t) }

def witness (P : Prog S Wb J Pos) : Prog S Wb J Pos :=
  { P with Raut := fun t => fill (P.Raut t), Rin := fun t => fill (P.Rin t) }

/-- The amended encryption equals projection of the old ciphertext pointwise,
with no change to its other fields. -/
theorem encrypt_project (M : HelperMap S J) (w : ℕ) (half : R) (p : MPK S Wb J Pos)
    (x : Pos → ℕ) (m : R) (r : EncCoins S Wb J Pos) :
    encrypt M w half (key M p) x m (coins r) = ct (encrypt M w half p x m r) := by
  have he (t : Pos) (d : Dig S.τ) :
      (encrypt M w half (key M p) x m (coins r)).cin t d =
        (ct (encrypt M w half p x m r)).cin t d := by
    by_cases h : d.1 = 0
    · simp only [encrypt, key, coins, ct, matrices, fill, h, ite_true]
      rw [top_input _ _ _ h, Matrix.vecMul_smul, Matrix.smul_vecMul, sub_self, add_zero]
    · simp only [encrypt, key, coins, ct, matrices, fill, ite_eq_right h]
      rfl
  have ha (t : Fin S.b) (d : Dig S.τ) :
      (encrypt M w half (key M p) x m (coins r)).caut t d =
        (ct (encrypt M w half p x m r)).caut t d := by
    by_cases h : d.1 = 0
    · simp only [encrypt, key, coins, ct, matrices, fill, h, ite_true]
      rw [top_helper M p _ _ _ h, Matrix.vecMul_smul, Matrix.smul_vecMul, sub_self, add_zero]
    · simp only [encrypt, key, coins, ct, matrices, fill, ite_eq_right h]
      rfl
  exact congrArg₂ (fun (a : Fin S.b → Dig S.τ → Col S.τ → R) (i : Pos → Dig S.τ → Col S.τ → R) =>
    { (encrypt M w half p x m r) with caut := a, cin := i })
      (funext fun t => funext (ha t)) (funext fun t => funext (he t))

theorem coins_bound {r : EncCoins S Wb J Pos} {N : NormSpec S} {U V : ℕ}
    (hr : CoinBounds N r U V) : CoinBounds N (coins r) U V where
  eb := hr.eb
  eh := hr.eh
  em := hr.em
  eaut t d i := by
    by_cases h : d.1 = 0
    · simp [coins, fill, h, N.nrm_zero]
    · simpa only [coins, fill, ite_eq_right h] using hr.eaut t d i
  ein := hr.ein
  edin t d i := by
    by_cases h : d.1 = 0
    · simp [coins, fill, h, N.nrm_zero]
    · simpa only [coins, fill, ite_eq_right h] using hr.edin t d i
  e0 := hr.e0

theorem witness_bound {P : Prog S Wb J Pos} {N : NormSpec S} {U V : ℕ}
    (hp : ProgBnd (N := N) P U V) : ProgBnd (N := N) (witness P) U V where
  Z := hp.Z
  R0 := hp.R0
  Rin t d i j := by
    by_cases h : d.1 = 0
    · simp [witness, fill, h, N.nrm_zero]
    · simpa only [witness, fill, ite_eq_right h] using hp.Rin t d i j
  Raut t d i j := by
    by_cases h : d.1 = 0
    · simp [witness, fill, h, N.nrm_zero]
    · simpa only [witness, fill, ite_eq_right h] using hp.Raut t d i j

variable [Fintype Wb]

/-- Projection preserves both programming equations, including their dependence
on the two different gadget ciphertexts. -/
theorem programmed (M : HelperMap S J) {w : ℕ} {p : MPK S Wb J Pos}
    {c : Ciphertext S Wb J Pos} {x : Pos → ℕ} {P : Prog S Wb J Pos}
    (hp : Programmed M w p c x P) :
    Programmed M w (key M p) (ct c) x (witness P) where
  a := hp.a
  A0 := hp.A0
  Ain t d := by
    by_cases h : d.1 = 0
    · simp only [key, ct, witness, matrices, fill, ite_eq_left h]
      rw [top_input _ _ _ h, Matrix.vecMul_zero, zero_add]
      rfl
    · simp only [key, ct, witness, matrices, fill, ite_eq_right h]
      exact hp.Ain t d
  Aaut t d := by
    by_cases h : d.1 = 0
    · simp only [key, ct, witness, matrices, fill, ite_eq_left h]
      rw [top_helper M p _ _ _ h, Matrix.vecMul_zero, zero_add]
      rfl
    · simp only [key, ct, witness, matrices, fill, ite_eq_right h]
      exact hp.Aaut t d

variable [Fintype J] [DecidableEq J]

/-- The projected simulation witness has the right image for every program. -/
theorem simulation (h8 : Lemma8 S) (M : HelperMap S J)
    (F : BP Pos) (hF : F.WF S.E.W) {p : MPK S Wb J Pos} {c : Ciphertext S Wb J Pos}
    {x : Pos → ℕ} (hx : ∀ t, x t < F.nsym) {P : Prog S Wb J Pos}
    (hp : Programmed M F.w p c x P) :
    SimForm M (abarOf (key M p)) (h1Of (key M p)) S.row0 S.row0
      (keyPK M (key M p) F) (F.eval x : R)
      (simKey M (key M p) F (ct c) x (witness P)) :=
  corollary1 M h8 F hF hx (programmed M hp)

omit [DecidableEq J] in
theorem correct {N : NormSpec S} (h8 : Lemma8 S) (M : HelperMap S J) {w : ℕ} (half : R)
    (p : MPK S Wb J Pos) (F : BP Pos) (hF : F.WF S.E.W) (hw : F.w = w) (x : Pos → ℕ)
    (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 0) (m : R) (r : EncCoins S Wb J Pos)
    {Bχ Bfl K : ℕ} (hD : 1 ≤ S.gfac) (hr : CoinBounds N r Bχ Bfl)
    (k : KCol Wb J S.τ S.E.W → R) (hk : ValidKey M (key M p) F k)
    (hK : RowBnd N k K) {Msg : Type*} (decode : R → Msg) (mm : Msg)
    (hdecode : ∀ e, N.nrm e ≤ corrBound S Wb J F.T Bχ Bfl K → decode (half * m + e) = mm) :
    decrypt decode M (key M p) F k (ct (encrypt M w half p x m r)) = mm := by
  rw [← encrypt_project]
  exact decrypt_correct_of_bounds h8 M half _ F hF hw x hx hFx m _
    hD (coins_bound hr) k hk hK decode mm hdecode

end AdvancedCryptography.ExpLUT.PublicRow
