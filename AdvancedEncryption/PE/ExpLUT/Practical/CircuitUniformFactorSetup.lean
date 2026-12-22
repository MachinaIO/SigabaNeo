import PE.ExpLUT.Practical.CircuitUniformFactorAnchor
import PE.ExpLUT.Practical.CircuitUniformEncode

/-! A bounded physical gate implementation of the entire encoded Setup
stage of FinitePE.core. All bit addresses are fixed at compile time. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable.Setup
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib BlockSampler SigabaNeo.Lattices
open PreimageSampling hiding row
open Compact hiding step
open CoinLoader.Gates SigabaNeo Cslib.Probability
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {p : Params} (H : FinitePE.Fits p)
variable {D : Ctx (Tapes p)}

open ExpLUTSaved.Uniform.SetupNet (count start step anchorsCost singles doubles finalCost helperIndex)
def work (p : Params) :=
  trapCost p + (singles p p.mBar + (anchorsCost p + (singles p 2 +
    (doubles p (FinitePE.m p) + (doubles p (FinitePE.helpers p) +
      (singles p (p.ell*FinitePE.m p) + (finalCost p + 0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1

include H

def single {n : ℕ} (h : Bus D (FinitePE.setupBits p) (fun t => t.2.1.val)) (idx : Fin n → ℕ) (hi : ∀ j, idx j < count p) :
    Build D (singles p n) (Vec n (Vec p.n Z))
      (fun t => gather fun j => FinitePE.rns p.n p.q p.qPrimes t.2.1.val
        (start p+idx j*step p)) := by
  apply collect (sv _ sz)
  exact fun j _ e => narrow H (h.trans e) _ (hi j)

def double {n : ℕ} (h : Bus D (FinitePE.setupBits p) (fun t => t.2.1.val)) (idx : Fin 2 → Fin n → ℕ)
    (hi : ∀ r j, idx r j < count p) :
    Build D (doubles p n) (Vec 2 (Vec n (Vec p.n Z)))
      (fun t => gather fun r => gather fun j => FinitePE.rns p.n p.q p.qPrimes t.2.1.val
        (start p+idx r j*step p)) := by
  apply collect (sv _ (sv _ sz))
  exact fun r _ e => single H (h.trans e) _ (hi r)

def compactRows (h : Bus D (FinitePE.setupBits p) (fun t => t.2.1.val)) (a : ℕ) (hi : a+4*companions p ≤ count p) :
    Build D (finalCost p) (Vec 2 (Vec (companions p) (Vec p.n Z)))
      (fun t => gather fun r => gather fun j =>
        FinitePE.rns p.n p.Q (p.qPrimes ++ p.pPrimes) t.2.1.val
          (start p+(a+2*(r.val*companions p+j.val))*step p)) := by
  apply collect (sv _ (sv _ sz))
  intro r G e
  apply collect (sv _ sz)
  intro j K w
  apply wide H ((h.trans e).trans w)
  have hh := Nat.mul_le_mul_right (companions p) r.isLt
  rw [Nat.succ_mul] at hh
  omega

def plan (bank : Bank D Prod.fst) (coins : Bus D (FinitePE.setupBits p) (fun t => t.2.1.val)) :
    Build D (work p) (Encoded (FinitePE.masterCode H))
      (fun t => FinitePE.setup p t.1 t.2.1.val) := by
  let a := p.mBar+4*p.mB
  let b := a+2+2*FinitePE.m p
  let c := b+2*FinitePE.helpers p
  have total : count p = c+p.ell*FinitePE.m p+4*companions p := rfl
  unfold FinitePE.setup
  apply Build.bind (trap H coins bank) (se _)
  intro G e T ht
  apply Build.bind (single H (coins.trans e) (n := p.mBar) Fin.val
    (by intro i; unfold count; omega)) (se _)
  intro J g L hl
  have gt := e.trans g
  have wt := sv _ (sv _ (sv _ sz)) g ht
  apply Build.bind (anchors H (coins.trans gt) wt hl) (se _)
  intro K k A ha
  apply Build.bind (single H (coins.trans (gt.trans k)) (n := 2) (fun j => a+j.val)
    (by intro j; rw [total]; unfold c b; omega)) (se _)
  intro M l d hd
  have gm := (gt.trans k).trans l
  apply Build.bind (double H (coins.trans gm) (n := FinitePE.m p)
    (fun r j => a+2+r.val*FinitePE.m p+j.val) (by
      intro r j
      have hr := Nat.mul_le_mul_right (FinitePE.m p) r.isLt
      rw [Nat.succ_mul] at hr
      rw [total]; unfold c b; omega)) (se _)
  intro N n init hi
  apply Build.bind (double H (coins.trans (gm.trans n)) (n := FinitePE.helpers p)
    (fun r j => b+((j.val/FinitePE.m p)*2+r.val)*FinitePE.m p+j.val%FinitePE.m p)
    (by intro r j; have := helperIndex p r j; rw [total]; unfold c; omega)) (se _)
  intro O o helper hh
  have go := (gm.trans n).trans o
  apply Build.bind (single H (coins.trans go) (n := p.ell*FinitePE.m p) (fun j => c+j.val)
    (by intro j; rw [total]; omega)) (se _)
  intro P u top hp
  apply Build.bind (v := 0) (f := fun t z => some ((A t,d t,init t,helper t,top t,z),T t))
    (compactRows H (coins.trans (go.trans u)) (c+p.ell*FinitePE.m p) total.ge) (se _)
  intro R v compact hc
  have pr := u.trans v
  have nr := o.trans pr
  have mr := n.trans nr
  have kr := l.trans mr
  have jr := k.trans kr
  apply Build.ret
  exact pair
    (pair (encodeVec fun r => encodeVec fun j =>
      encodePoly H.hQ H.QBits (sv _ sz kr (ha r j)))
    (pair (encodeVec fun j => encodePoly H.hq H.qBits (sv _ sz mr (hd j)))
    (pair (encodeVec fun r => encodeVec fun j =>
      encodePoly H.hq H.qBits (sv _ sz nr (hi r j)))
    (pair (encodeVec fun r => encodeVec fun j =>
      encodePoly H.hq H.qBits (sv _ sz pr (hh r j)))
    (pair (encodeVec fun j => encodePoly H.hq H.qBits (sv _ sz v (hp j)))
      (encodeVec fun r => encodeVec fun j => encodePoly H.hQ H.QBits (hc r j)))))))
    (encodeVec fun i => encodeVec fun j => encodePoly H.hq H.qBits (sv _ sz jr (wt i j)))

end
end ExpLUTSaved.Uniform.Variable.Setup
