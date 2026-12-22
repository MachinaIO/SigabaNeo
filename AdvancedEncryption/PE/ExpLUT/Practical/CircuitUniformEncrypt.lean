import PE.ExpLUT.Practical.CircuitUniformFields

/-! The six deterministic output blocks of FinitePE.encrypt. The helper and
bottom components are materialized before any encrypted companion uses them. -/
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

variable {K : S → PK p} {s : S → Big p} {x : S → Attr p} {b : Sig S} {E : S → CT p}

def sqCost (p : Params) := p.n*transferCost (large p) (small p)
def qAdd (p : Params) := p.n*addCost (small p)
def QAdd (p : Params) := p.n*addCost (large p)
def qSub (p : Params) := p.n*subCost (small p)
def QSub (p : Params) := p.n*subCost (large p)
def qMul (p : Params) := p.n*convCost p.n (small p)
def QMul (p : Params) := p.n*convCost p.n (large p)
def payloadCost (p : Params) := sqCost p+autCost p.n (small p)+qMul p+qAdd p
def firstCost (p : Params) := QMul p+QAdd p+QAdd p
def commonCost (p : Params) := sqCost p+qMul p+qAdd p+qAdd p
def msgCost (p : Params) := commonCost p+p.n*choiceCost (small p)+qAdd p
def helperCost (p : Params) := commonCost p+payloadCost p+qSub p
def topCost (p : Params) :=
  shiftedCost p.n p.alphabet (small p)+payloadCost p+qMul p+
    (sqCost p+(0+autCost p.n (small p))+qMul p)+qSub p+qAdd p

def pay (p : Params) (s : Big p) (k j : ℕ) :=
  negacyclicMul (autCoeffs p.n k (secret p s)) (gad p 0 j) + gad p 1 j

include h
def payloadPlan (hs : Wide p G s) (k j : ℕ) :
    PolyPlan G (payloadCost p) (fun t => pay p (s t) k j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact pAdd (v := 0) h.qBits (pMul (v := 0) h.qBits (pAut h.qBits (secretPlan h hs) k)
    (constant (gad p 0 j))) (constant (gad p 1 j))

def common {a c d : S → R p} (hs : Wide p G s)
    (ha : PolyPlan G 0 a) (hc : PolyPlan G 0 c) (hd : Narrow p G d) :
    PolyPlan G (commonCost p)
      (fun t => negacyclicMul (secret p (s t)) (a t)+c t+d t) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact pAdd (v := 0) h.qBits (pAdd (v := 0) h.qBits (pMul (v := 0) h.qBits (secretPlan h hs) ha) hc) (available hd)

def first (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (x : S → Attr p) (b : Sig S) (i : Fin p.mB) :
    PolyPlan G (firstCost p) (fun t => (encrypt (K t) (x t) (b t) (s t) (E t)).1 i) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  have r := pAdd h.QBits (pAdd h.QBits
    (pMul h.QBits (available hs) (available (hk.1 0 i))) (available (hk.1 1 i)))
      (available (he.1 i))
  simp only [zero_add] at r
  exact r

def msg (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (x : S → Attr p) (hb : Known G b) :
    PolyPlan G (msgCost p) (fun t => (encrypt (K t) (x t) (b t) (s t) (E t)).2.1) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact pAdd h.qBits (common h hs (available (hk.2.1 0)) (available (hk.2.1 1)) he.2.1)
    (message h.qBits hb)

def init (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (x : S → Attr p) (b : Sig S) (j : Fin (m p)) :
    PolyPlan G (helperCost p) (fun t => (encrypt (K t) (x t) (b t) (s t) (E t)).2.2.1 j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact pSub h.qBits (common h hs (atDefault (hk.2.2.1 0) j) (atDefault (hk.2.2.1 1) j)
    (he.2.2.1 j)) (payloadPlan h hs 1 j)

def helper (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (x : S → Attr p) (b : Sig S) (i : Fin (helpers p)) :
    PolyPlan G (helperCost p)
      (fun t => (encrypt (K t) (x t) (b t) (s t) (E t)).2.2.2.1 i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let k := p.helperIndices[i.val/m p]?.getD 1
  let j := i.val%m p
  exact pSub h.qBits (common h hs (helperKey hk k 0 j) (helperKey hk k 1 j)
    (he.2.2.2.1 i)) (payloadPlan h hs k j)

def top (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (hx : Vec p.ell Index G x) (b : Sig S) (i : Fin (p.ell*m p)) :
    PolyPlan G (topCost p)
      (fun t => (encrypt (K t) (x t) (b t) (s t) (E t)).2.2.2.2.1 i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let a := i.val/m p
  let j := i.val%m p
  have z : PolyPlan G (shiftedCost p.n p.alphabet (small p))
      (fun t => mono (n := p.n) (p.w*(if ha : a < p.ell then (x t ⟨a,ha⟩).val else 0))
        (1 : ZMod p.q)) := by
    by_cases ha : a < p.ell
    · simp only [dite_eq_left ha]
      exact shifted h.qBits (hx ⟨a,ha⟩) p.w
    · simp only [dite_eq_right ha]
      exact (constant _).pad (Nat.zero_le _)
  exact pAdd (v := 0) h.qBits (pSub h.qBits (pMul h.qBits z (payloadPlan h hs 1 j))
    (pMul h.qBits (secretPlan h hs) (topKey h hk a j))) (available (he.2.2.2.2.1 i))

def autBig (p : Params) := 0+autCost p.n (large p)
def subtrahend (p : Params) := autBig p+(bottomCost p+wideDigitCost p)+QMul p
def companionCost (p : Params) :=
  autBig p+QMul p+QAdd p+QAdd p+subtrahend p+QSub p

def companion (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    {C : S → CT p} (hc : CipherW p G C) (i : Fin (companions p)) :
    PolyPlan G (companionCost p) (fun t =>
      let a := i.val/2/p.tau/m p
      let u := autCoeffs p.n (mask p a) (s t)
      let y := bottom (K t) (C t) a (i.val/2/p.tau%m p)
      let z : Big p := fun j => (p.p : ZMod p.Q) * (digit p (i.val/2%p.tau) y j : ZMod p.Q)
      negacyclicMul u ((toPublic (K t)).compressed 0 i) + (toPublic (K t)).compressed 1 i +
        (E t).2.2.2.2.2 i - (if i.val % 2 = 0 then negacyclicMul u z else z)) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  let a := i.val/2/p.tau/m p
  have u := pAut h.QBits (available hs) (mask p a)
  have z := wideDigit h (bottomPlan h hk hc a (i.val/2/p.tau%m p)) (i.val/2%p.tau)
  have left := pAdd h.QBits (pAdd h.QBits (pMul h.QBits u (compressedKey hk 0 i))
    (compressedKey hk 1 i)) (available (he.2.2.2.2.2 i))
  by_cases hi : i.val % 2 = 0
  · simp only [ite_eq_left hi]
    exact pSub h.QBits left (pMul h.QBits u z)
  · simp only [ite_eq_right hi]
    have le : bottomCost p+wideDigitCost p ≤ subtrahend p := by unfold subtrahend; omega
    exact pSub h.QBits left (z.pad le)

end
end ExpLUTSaved.Uniform.EncNet
