import PE.ExpLUT.Practical.CircuitAnchor
import PE.ExpLUT.Practical.CircuitSerialize

/-! A bounded physical gate implementation of the entire encoded Setup
stage of FinitePE.core. All bit addresses are fixed at compile time. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.SetupNet
open Net RingNet Cslib BlockSampler PreimageSampling Compact SigabaNeo.Lattices
open CoinLoader.Gates SigabaNeo Cslib.Probability
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {p : Params} (H : FinitePE.Fits p)
variable {D : Ctx (Tapes p)}

def singles (p : Params) (n : ℕ) := rows n (narrowCost p)
def doubles (p : Params) (n : ℕ) := rows 2 (singles p n)
def finalCost (p : Params) := rows 2 (rows (companions p) (wideCost p))

def work (p : Params) (f : CDT.Factors) :=
  trapCost p f + (singles p p.mBar + (anchorsCost p + (singles p 2 +
    (doubles p (FinitePE.m p) + (doubles p (FinitePE.helpers p) +
      (singles p (p.ell*FinitePE.m p) + (finalCost p + 0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1

include H

theorem single {n : ℕ} (h : src _ ⊆ D) (idx : Fin n → ℕ) (hi : ∀ j, idx j < count p) :
    Build D (singles p n) (Vec n (Vec p.n Z))
      (fun t => gather fun j => FinitePE.rns p.n p.q p.qPrimes t.val
        (start p+idx j*step p)) := by
  apply collect (sv _ sz)
  exact fun j _ e => narrow H (h.trans e) _ (hi j)

theorem double {n : ℕ} (h : src _ ⊆ D) (idx : Fin 2 → Fin n → ℕ)
    (hi : ∀ r j, idx r j < count p) :
    Build D (doubles p n) (Vec 2 (Vec n (Vec p.n Z)))
      (fun t => gather fun r => gather fun j => FinitePE.rns p.n p.q p.qPrimes t.val
        (start p+idx r j*step p)) := by
  apply collect (sv _ (sv _ sz))
  exact fun r _ e => single H (h.trans e) _ (hi r)

theorem compactRows (h : src _ ⊆ D) (a : ℕ) (hi : a+4*companions p ≤ count p) :
    Build D (finalCost p) (Vec 2 (Vec (companions p) (Vec p.n Z)))
      (fun t => gather fun r => gather fun j =>
        FinitePE.rns p.n p.Q (p.qPrimes ++ p.pPrimes) t.val
          (start p+(a+2*(r.val*companions p+j.val))*step p)) := by
  apply collect (sv _ (sv _ sz))
  intro r G e
  apply collect (sv _ sz)
  intro j K w
  apply wide H ((h.trans e).trans w)
  have hh := Nat.mul_le_mul_right (companions p) r.isLt
  rw [Nat.succ_mul] at hh
  omega

omit H in
theorem helperIndex (p : Params) (r : Fin 2) (j : Fin (FinitePE.helpers p)) :
    ((j.val/FinitePE.m p)*2+r.val)*FinitePE.m p+j.val%FinitePE.m p <
      2*FinitePE.helpers p := by
  let d := FinitePE.m p
  let l := p.helperIndices.length
  have hj : j.val < l*d := j.isLt
  have hd : 0 < d := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hq := (Nat.div_lt_iff_lt_mul hd).mpr hj
  have hr := Nat.mod_lt j.val hd
  have h1 := Nat.mul_le_mul_right d (show (j.val/d)*2+r.val+1 ≤ 2*l by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at h1
  change (j.val/d*2+r.val)*d+j.val%d < 2*(l*d)
  omega

theorem plan (f : CDT.Factors) :
    Build (src (FinitePE.setupBits p)) (work p f) (Encoded (FinitePE.masterCode H))
      (fun t => FinitePE.setup p f t.val) := by
  let a := p.mBar+4*p.mB
  let b := a+2+2*FinitePE.m p
  let c := b+2*FinitePE.helpers p
  have total : count p = c+p.ell*FinitePE.m p+4*companions p := rfl
  unfold FinitePE.setup
  apply Build.bind (trap H Set.Subset.rfl f) (se _)
  intro G e T ht
  apply Build.bind (single H e (n := p.mBar) Fin.val
    (by intro i; unfold count; omega)) (se _)
  intro J g L hl
  have gt := e.trans g
  have wt := sv _ (sv _ (sv _ sz)) g ht
  apply Build.bind (anchors H gt wt hl) (se _)
  intro K k A ha
  apply Build.bind (single H (gt.trans k) (n := 2) (fun j => a+j.val)
    (by intro j; rw [total]; unfold c b; omega)) (se _)
  intro M l d hd
  have gm := (gt.trans k).trans l
  apply Build.bind (double H gm (n := FinitePE.m p)
    (fun r j => a+2+r.val*FinitePE.m p+j.val) (by
      intro r j
      have hr := Nat.mul_le_mul_right (FinitePE.m p) r.isLt
      rw [Nat.succ_mul] at hr
      rw [total]; unfold c b; omega)) (se _)
  intro N n init hi
  apply Build.bind (double H (gm.trans n) (n := FinitePE.helpers p)
    (fun r j => b+((j.val/FinitePE.m p)*2+r.val)*FinitePE.m p+j.val%FinitePE.m p)
    (by intro r j; have := helperIndex p r j; rw [total]; unfold c; omega)) (se _)
  intro O o helper hh
  have go := (gm.trans n).trans o
  apply Build.bind (single H go (n := p.ell*FinitePE.m p) (fun j => c+j.val)
    (by intro j; rw [total]; omega)) (se _)
  intro P u top hp
  apply Build.bind (v := 0) (f := fun t z => some ((A t,d t,init t,helper t,top t,z),T t))
    (compactRows H (go.trans u) (c+p.ell*FinitePE.m p) total.ge) (se _)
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

def stage (H : FinitePE.Fits p) (f : CDT.Factors) :=
  FinitePE.stage FinitePE.unitCode (FinitePE.masterCode H) (FinitePE.setupBits p)
    (fun _ => FinitePE.setup p f)
def charge (H : FinitePE.Fits p) (f : CDT.Factors) :=
  area (FinitePE.setupBits p) (work p f) ((FinitePE.masterCode H).bits+1)

theorem realize (f : CDT.Factors) :
    ∃ C : Circuit (stage H f),
      C.cells = FinitePE.setupBits p + work p f + 1 ∧
      C.gates.length ≤ work p f*3+((FinitePE.masterCode H).bits+1) ∧
      (program C).compile.cost ≤ charge H f ∧
      (program C).compile.run [] = (BitString.uniformList (FinitePE.setupBits p)).map
        (fun c => (FinitePE.masterCode H).put (FinitePE.setup p f c)) ∧
      ∀ c pad : List Bool, c.length = FinitePE.setupBits p →
        pad.length = FinitePE.setupBits p+2+(program C).time →
        FiniteTM.replay (program C).compile [] (c++pad) =
          pure (true,(FinitePE.masterCode H).put (FinitePE.setup p f c)) := by
  obtain ⟨C,a,b,h⟩ := serialize (run := FinitePE.setup p f) (plan H f)
  have ev (c : List Bool) : (stage H f).eval [] c =
      (FinitePE.masterCode H).put (FinitePE.setup p f c) :=
    FinitePE.stage_eval _ _ _ _ () c
  refine ⟨C,a,b,h,?_,fun c pad hc hp => ?_⟩
  · rw [← funext ev]
    exact (program C).run [] le_rfl
  · rw [← ev]
    exact (program C).fixed [] c pad le_rfl hc hp

end
end ExpLUTSaved.SetupNet
