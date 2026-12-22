import PE.ExpLUT.Practical.CircuitUniformMatrix

/-! Complete private and public products, dynamic attribute selection,
and the radix route with a stored accumulator between successive digits. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

variable {K : S → PK p} {C : S → CT p} {A : S → Pair p} {F : S → BP p}

def autoP (p : Params) := 0+autCost p.n (small p)
def fromTop (p : Params) := 0+(autoP p+decompP p)+timesP p
def fromLow (p : Params) := 0+(bottomCost p+decompP p)+timesP p
def compactP (p : Params) := sumP p p.tau (productP p (dcP p) 0)
def upper (p : Params) := sumP p p.tau (fromTop p) + compactP p + plusP p
def lower (p : Params) := sumP p p.tau (fromTop p+fromLow p+plusP p) + compactP p + plusP p
def mixCost (p : Params) := storeCost p (upper p) (lower p)
def readMix (p : Params) := storeCost p (pickP p (p.ell+1) (upper p))
  (pickP p (p.ell+1) (lower p))
def rotateCost (p : Params) := storeCost p (autoP p) (autoP p)
def postCost (p : Params) := storeCost p (productP p 0 0) (0+productP p 0 0+plusP p)
def radixCost (p : Params) := rotateCost p+(mixCost p+postCost p)

theorem col (i : Fin (m p)) : i.val < cols p := by
  have := i.isLt
  unfold cols; omega
theorem row (i : Fin (m p)) : i.val/p.tau < rowsN p :=
  (Nat.div_le_self _ _).trans_lt (i.isLt.trans_le (Nat.le_add_right _ _))
theorem lo (i : Fin p.tau) : i.val < cols p := by
  have := i.isLt
  unfold cols m; omega
theorem hi (i : Fin p.tau) : p.tau+i.val < cols p := by
  have := i.isLt
  unfold cols m; omega

include h
def topMix (k : PublicW p G K) (x : Stored p G A) (a : ℕ)
    (r : Fin (rowsN p)) (j : ℕ) :
    PolyPlan G (upper p) (fun t => mulPK (toPublic (K t)) a (A t).1 r j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold mulPK
  apply pAdd h.qBits
  · apply pSum h
    intro d
    exact pMul h.qBits (x.top r.isLt (lo d)) (pDec h (topKey h k a j) d)
  · apply pSum h
    intro d
    apply pProduct h
    · intro i
      exact pDc h (compressedKey k r (offset p a j d (i.val/p.tau))) (i.val%p.tau)
    · intro i
      exact x.top (row i) (hi d)

def lowMix (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A)
    (a j : ℕ) :
    PolyPlan G (lower p) (fun t => (multiply (K t) (C t) a (A t)).2 j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [multiply]
  apply pAdd h.qBits
  · apply pSum h
    intro d
    exact pAdd h.qBits (pMul h.qBits (x.low (lo d)) (pDec h (topKey h k a j) d))
      (pMul h.qBits (x.low (hi d)) (pDec h (bottomPlan h k c a j) d))
  · apply pSum h
    intro d
    apply pProduct h
    · intro i
      exact pDc h (atDefault c.2.2.2.2.2 (offset p a j d (i.val/p.tau))) (i.val%p.tau)
    · intro i
      exact x.top (row i) (hi d)

def mix (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A) (a : ℕ) :
    Calc G (mixCost p) (Stored p) (fun t => multiply (K t) (C t) a (A t)) :=
  materialize (fun r j => topMix h k x a r j) (fun j => lowMix h k c x a j)

def chooseMix (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A)
    {a : S → Fin (p.ell+1)} (w : Index G a) :
    Calc G (readMix p) (Stored p) (fun t => multiply (K t) (C t) (a t) (A t)) := by
  apply materialize
  · intro r j
    exact pick h (a := fun t i => mulPK (toPublic (K t)) i (A t).1 r j) w
      (fun i => topMix h k x i r j)
  · intro j
    exact pick h (a := fun t i => (multiply (K t) (C t) i (A t)).2 j) w
      (fun i => lowMix h k c x i j)

def rotate (l : ℕ) (A : Pair p) : Pair p :=
  (fun r j => autCoeffs p.n l (A.1 r j),fun j => autCoeffs p.n l (A.2 j))

def rotateNet (x : Stored p G A) (l : ℕ) :
    Calc G (rotateCost p) (Stored p) (fun t => rotate l (A t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact materialize (fun r j => pAut h.qBits (x.top r.isLt j.isLt) l)
    (fun j => pAut h.qBits (x.low j.isLt) l)

def post (K : PK p) (C : CT p) (l : ℕ) (T : Pair p) : Pair p :=
  (product p ((toPublic K).H l) T.1,
    fun j => T.2 j + product p (fun _ i => atD C.2.2.2.1 (base p l i)) T.1 0 j)

def postNet (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A) (l : ℕ) :
    Calc G (postCost p) (Stored p) (fun t => post (K t) (C t) l (A t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold post
  apply materialize
  · intro r j
    exact pProduct h (fun i => helperKey k l r i) (fun i => x.top (row i) j.isLt)
  · intro j
    apply pAdd h.qBits (x.low j.isLt)
    exact pProduct h (fun i => atDefault c.2.2.2.1 (base p l i))
      (fun i => x.top (row i) j.isLt)

def radix (K : PK p) (C : CT p) (e : ℕ) (B : Pair p) (t : ℕ) :=
  let d := e / p.B^t % p.B
  if d = 0 then B else
    let l := group p (d*p.B^t)
    let a := p.ell + t*(p.B-1) + (d-1)
    post K C l (multiply K C a (rotate l B))

def radixNet (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A) (e t : ℕ) :
    Calc G (radixCost p) (Stored p) (fun s => radix (K s) (C s) e (A s) t) := by
  by_cases z : e / p.B^t % p.B = 0
  · simp only [radix,ite_eq_left z]
    exact (Calc.val stableStored x).pad (Nat.zero_le _)
  simp only [radix,ite_eq_right z]
  let d := e / p.B^t % p.B
  let l := group p (d*p.B^t)
  let a := p.ell + t*(p.B-1) + (d-1)
  apply (rotateNet h x l).thenDo
  intro D g y
  apply (mix h ((publicParser h).stable g k) ((cipherParser h).stable g c) y a).thenDo
  intro L f w
  exact postNet h ((publicParser h).stable (g.trans f) k)
    ((cipherParser h).stable (g.trans f) c) w l L (Sub.refl _)
  exact Sub.refl _

omit h in
def foldNet {B : S → α} {a : S → α → β → α} {W : Ctx S → (S → α) → Type}
    (st : Stable W) (x : W G B)
    (f : ∀ D, G ≼ₛ D → ∀ y, W D y → ∀ i, Calc D u W (fun t => a t (y t) i))
    (l : List β) : Calc G (l.length*u) W (fun t => l.foldl (a t) (B t)) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil,zero_mul,List.foldl_nil]; exact Calc.val st x
  | append_singleton l i ih =>
    simp only [List.length_append,List.length_singleton,Nat.succ_mul,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    apply ih.thenDo
    intro D e w
    exact f D e _ w i D (Sub.refl _)

def routeNet (k : PublicW p G K) (c : CipherW p G C) (x : Stored p G A) (e : ℕ) :
    Calc G (p.r*radixCost p) (Stored p) (fun s => route (K s) (C s) (A s) e) := by
  have a := foldNet (a := fun t => radix (K t) (C t) e) (u := radixCost p)
    stableStored x (fun _ g _ y i => radixNet h ((publicParser h).stable g k)
      ((cipherParser h).stable g c) y e i) (List.range p.r)
  rw [List.length_range] at a
  exact a

end
end ExpLUTSaved.Uniform.DecNet
