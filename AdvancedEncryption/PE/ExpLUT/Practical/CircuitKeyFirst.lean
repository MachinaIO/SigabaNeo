import PE.ExpLUT.Practical.CircuitKeyCost
import PE.ExpLUT.Practical.ColumnRetry

/-! A first-success scan over a fixed number of candidates. Rejection
of any whole candidate discards its payload. The work counts all branches,
including the branches after the first success. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) {A : S → Input p}
open DecNet
open SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}

def Select (W : Ctx S → (S → α) → Prop) (u : ℕ) :=
  ∀ {G : Ctx S} {c : Sig S} {x y : S → α}, Known G c → W G x → W G y →
    ∃ H, Plan G H u ∧ W H (fun t => if c t then x t else y t)

def firstCost (r u v : ℕ) := r*(u+1+v)
theorem firstNet {U : Ctx S → (S → α) → Prop} (st : Stable U)
    (zero : ∀ G, ∃ x, U G x) (mux : Select U v) {x : S → Fin r → Option α}
    (plans : ∀ i, ∀ D, G ⊆ D → Build D u U (fun t => x t i)) :
    Build G (firstCost r u v) U (fun t => Extension.first r (x t)) := by
  induction r generalizing G with
  | zero =>
    obtain ⟨a,w⟩ := zero G
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),kc false,a,w,by simp [Extension.first]⟩
  | succ r ih =>
    obtain ⟨_,b,y,p,l,e⟩ := plans 0 G (Set.Subset.refl _)
    let f (t : S) (i : Fin r) := x t i.succ
    obtain ⟨_,d,z,q,w,o⟩ := ih (x := f) fun i _ g => plans i.succ _ (b.sub.trans g)
    obtain ⟨_,s,hg⟩ := gate (y.up d) z (· || ·)
    obtain ⟨_,j,m⟩ := mux (y.up (d.seq s)) (st (d.seq s).sub l) (st s.sub w)
    have cost : u+firstCost r u v+1+v = firstCost (r+1) u v := by
      unfold firstCost
      rw [Nat.succ_mul]
      omega
    have first (t : S) : Extension.first (r+1) (x t) =
        if (x t 0).isSome then x t 0 else Extension.first r (f t) := by
      rw [Extension.first]
      cases x t 0 <;> rfl
    refine ⟨_,(((b.seq d).seq s).seq j).weaken cost.le,?_,_,m,?_⟩
    · convert hg.up j using 1
      funext t
      simp only [first]
      cases x t 0 <;> simp
    intro t
    simp only [first]
    by_cases h0 : (x t 0).isSome
    · simp only [ite_eq_left h0]; exact e t
    simp only [ite_eq_right h0]; exact o t

include h
theorem coefficientSelect : Select (S := S) (Z (q := p.q)) (choiceCost (small p)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  intro G c x y w a b
  exact chooseZ h.qBits w a b

def selectCost (p : Params) := p.mBar*muxP p+p.tau*muxP p
theorem columnSelect : Select (S := S) (Col p) (selectCost p) := by
  intro D c x y w u v
  have side {n : ℕ} {L : Ctx S} {a b : S → Fin n → R p}
      (j : Known L c) (h₁ : Vec n (Narrow p) L a) (h₂ : Vec n (Narrow p) L b) :
      ∃ H, Plan L H (n*muxP p) ∧ Vec n (Narrow p) H (fun t => if c t then a t else b t) := by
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
end ExpLUTSaved.KeyNet
