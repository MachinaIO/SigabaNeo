import PE.ExpLUT.Practical.CircuitUniformPoly
import PE.ExpLUT.Practical.CircuitUniformAnchor

/-! Typed representations of the project's public and ciphertext fields.
All formats use the actual codecs, including their exact bit widths. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 380000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

abbrev Narrow (p : Params) := @Vec S (ZMod p.q) p.n Z
abbrev Wide (p : Params) := @Vec S (ZMod p.Q) p.n Z
abbrev PublicW (p : Params) : Ctx S → (S → PK p) → Type :=
  Both (Vec 2 (Vec p.mB (Wide p))) (Both (Vec 2 (Narrow p))
    (Both (Vec 2 (Vec (m p) (Narrow p))) (Both (Vec 2 (Vec (helpers p) (Narrow p)))
      (Both (Vec (p.ell*m p) (Narrow p)) (Vec 2 (Vec (companions p) (Wide p)))))))
abbrev CipherW (p : Params) : Ctx S → (S → CT p) → Type :=
  Both (Vec p.mB (Wide p)) (Both (Narrow p)
    (Both (Vec (m p) (Narrow p)) (Both (Vec (helpers p) (Narrow p))
      (Both (Vec (p.ell*m p) (Narrow p)) (Vec (companions p) (Wide p))))))
abbrev Attributes (p : Params) : Ctx S → (S → Attr p × Bool) → Type :=
  Both (Vec p.ell Index) Known

def qRead (p : Params) := p.n * (small p * modStep (small p))
def QRead (p : Params) := p.n * (large p * modStep (large p))
def pkRead (p : Params) := 2*(p.mB*QRead p) + (2*qRead p + (2*(m p*qRead p) +
  (2*(helpers p*qRead p) + (p.ell*m p*qRead p + 2*(companions p*QRead p)))))
def ctRead (p : Params) := p.mB*QRead p + (qRead p + (m p*qRead p +
  (helpers p*qRead p + (p.ell*m p*qRead p + companions p*QRead p))))
def attrRead (p : Params) := p.ell * (p.alphabet*modStep p.alphabet)+0

include h
def parseQ : Parser (wide h) (Wide (S := S) p) (QRead p) := scalar h.hQ h.QBits
def parseq : Parser (narrow h) (Narrow (S := S) p) (qRead p) := scalar h.hq h.qBits
def publicParser : Parser (pkCode h) (PublicW (S := S) p) (pkRead p) :=
  (((parseQ h).vec _).vec _).prod (((parseq h).vec _).prod ((((parseq h).vec _).vec _).prod
    ((((parseq h).vec _).vec _).prod (((parseq h).vec _).prod (((parseQ h).vec _).vec _)))))
def cipherParser : Parser (ctCode h) (CipherW (S := S) p) (ctRead p) :=
  ((parseQ h).vec _).prod ((parseq h).prod (((parseq h).vec _).prod
    (((parseq h).vec _).prod (((parseq h).vec _).prod ((parseQ h).vec _)))))
def attrParser : Parser (attrCode p) (Attributes (S := S) p) (attrRead p) := by
  have hp : 0 < p.alphabet := h.alg.2.2.2.2.2.2.2.2.2.1
  exact ((indexParser hp).vec p.ell).prod bitParser

def masterParser : Parser (masterCode h)
    (Both (PublicW (S := S) p) (Vec p.mBar (Vec p.tau (Narrow p))))
    (pkRead p + p.mBar*(p.tau*qRead p)) :=
  (publicParser h).prod (((parseq h).vec _).vec _)
def decParser : Parser (decCode h)
    (Both (PublicW (S := S) p) (Both (Vec p.keyLength (Narrow p)) (CipherW p)))
    (pkRead p+(p.keyLength*qRead p+ctRead p)) :=
  (publicParser h).prod (((parseq h).vec _).prod (cipherParser h))

variable {K : S → PK p} {C : S → CT p}
omit h in
def helperKey (hp : PublicW p G K) (k r j : ℕ) :
    PolyPlan G 0 (fun t => (toPublic (K t)).H k r j) :=
  atDefault (hp.2.2.2.1 (if r = 0 then 0 else 1)) (base p k j)

omit h in
def compressedKey (hp : PublicW p G K) (r j : ℕ) :
    PolyPlan G 0 (fun t => (toPublic (K t)).compressed r j) :=
  atDefault (hp.2.2.2.2.2 (if r = 0 then 0 else 1)) j

def topKey (hp : PublicW p G K) (a j : ℕ) :
    PolyPlan G (0+autCost p.n (small p)) (fun t => (toPublic (K t)).top a j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  by_cases ha : a < p.ell
  · simp only [toPublic,ite_eq_left ha]
    exact (atDefault hp.2.2.2.2.1 _).pad (Nat.zero_le _)
  · simp only [toPublic,ite_eq_right ha]
    exact pAut h.qBits (helperKey hp (group p (p.W-switchExponent p a)) 0 j) (mask p a)

def bottomCost (p : Params) := p.n*subCost (small p) + autCost p.n (small p)
def bottomPlan (hp : PublicW p G K) (hc : CipherW p G C) (a j : ℕ) :
    PolyPlan G (bottomCost p) (fun t => bottom (K t) (C t) a j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  by_cases ha : a < p.ell
  · simp only [bottom,ite_eq_left ha]
    exact (atDefault hc.2.2.2.2.1 _).pad (Nat.zero_le _)
  · simp only [bottom,ite_eq_right ha]
    let k := group p (p.W-switchExponent p a)
    have r := pSub h.qBits (helperKey hp k 1 j) (atDefault hc.2.2.2.1 (base p k j))
    simpa only [bottomCost,zero_add] using pAut h.qBits r (mask p a)

end
end ExpLUTSaved.Uniform.EncNet
