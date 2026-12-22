import PE.ExpLUT.Practical.CircuitUniformKeyStage

/-! A first-success scan over a fixed number of candidates. Rejection
of any whole candidate discards its payload. The work counts all branches,
including the branches after the first success. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}

def Select (W : Ctx S → (S → α) → Type) (u : ℕ) :=
  ∀ {G : Ctx S} {c : Sig S} {x y : S → α}, Known G c → W G x → W G y →
    Σ H, Plan G H u ×' W H (fun t => if c t then x t else y t)

def firstCost (r u v : ℕ) := r*(u+1+v)
def firstCore {U : Ctx S → (S → α) → Type} (st : Stable U)
    (zero : ∀ G, Σ x, U G x) (mux : Select U v) {x : Erased (S → Fin r → Option α)}
    (plans : ∀ i, ∀ D, G ≼ₛ D → Build D u U (fun t => x.out t i)) :
    Build G (firstCost r u v) U (fun t => Extension.first r (x.out t)) := by
  induction r generalizing G with
  | zero =>
    obtain ⟨a,w⟩ := zero G
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),kc false,a,w,by simp [Extension.first]⟩
  | succ r ih =>
    obtain ⟨D,b,y,p,l,e⟩ := plans 0 G (Sub.refl _)
    have recurse := ih (G := D) (x := Erased.mk (fun t i => x.out t i.succ))
    rw [Erased.out_mk] at recurse
    obtain ⟨_,d,z,q,w,o⟩ := recurse fun i _ g => plans i.succ _ (b.sub.trans g)
    obtain ⟨F,s,hg⟩ := gate (y.up d) z (· || ·)
    have flag : Known F y.signal := by
      rw [y.signal_eq]
      exact y.up (d.seq s)
    obtain ⟨_,j,m⟩ := mux flag (st (d.seq s).sub l) (st s.sub w)
    have cost : u+firstCost r u v+1+v = firstCost (r+1) u v := by
      unfold firstCost
      rw [Nat.succ_mul]
      omega
    have first (t : S) : Extension.first (r+1) (x.out t) =
        if (x.out t 0).isSome then x.out t 0 else Extension.first r (fun i => x.out t i.succ) := by
      rw [Extension.first]
      cases x.out t 0 <;> rfl
    refine ⟨_,(((b.seq d).seq s).seq j).weaken cost.le,?_,_,m,?_⟩
    · convert hg.up j using 1
      funext t
      simp only [first]
      cases x.out t 0 <;> simp
    intro t
    simp only [first,y.signal_eq]
    by_cases h0 : (x.out t 0).isSome
    · simp only [ite_eq_left h0]; exact e t
    simp only [ite_eq_right h0]; exact o t

@[macro_inline] def firstNet {U : Ctx S → (S → α) → Type} (st : Stable U)
    (zero : ∀ G, Σ x, U G x) (mux : Select U v) {x : S → Fin r → Option α}
    (plans : ∀ i, ∀ D, G ≼ₛ D → Build D u U (fun t => x t i)) :
    Build G (firstCost r u v) U (fun t => Extension.first r (x t)) := by
  have f := firstCore (G := G) (u := u) st zero mux (x := Erased.mk x)
  rw [Erased.out_mk] at f
  exact f plans

include h
def coefficientSelect : Select (S := S) (Z (q := p.q)) (choiceCost (small p)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  intro G c x y w a b
  exact chooseZ h.qBits w a b

def selectCost (p : Params) := p.mBar*muxP p+p.tau*muxP p
def columnSelect : Select (S := S) (Col p) (selectCost p) := by
  intro D c x y w u v
  have side {n : ℕ} {L : Ctx S} {a b : S → Fin n → R p}
      (j : Known L c) (h₁ : Vec n (Narrow p) L a) (h₂ : Vec n (Narrow p) L b) :
      Σ H, Plan L H (n*muxP p) ×' Vec n (Narrow p) H (fun t => if c t then a t else b t) := by
    apply vector (sv _ sz)
    intro i T e
    simp only [ite_apply]
    exact pMux h (j.inc e) (sv _ sz e (h₁ i)) (sv _ sz e (h₂ i))
  obtain ⟨_,r,a⟩ := side w u.1 v.1
  obtain ⟨_,s,b⟩ := side (w.up r) (scol r.sub u).2 (scol r.sub v).2
  refine ⟨_,r.seq s,?_,?_⟩
  · simpa only [apply_ite Prod.fst] using sv _ (sv _ sz) s.sub a
  · simpa only [apply_ite Prod.snd] using b

end
end ExpLUTSaved.Uniform.KeyNet
