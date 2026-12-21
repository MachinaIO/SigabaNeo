import PE.ExpLUT.Practical.CircuitKeyAssemble

/-! Extension draws, all preimage columns and the complete classical key body. -/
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

theorem wirePull {A B : Ctx α} (z : S → α) (p : Plan A B u)
    (h : ∀ x, Known A x → Known G (x ∘ z)) :
    ∃ H, Plan G H u ∧ ∀ x, Known B x → Known H (x ∘ z) := by
  induction p generalizing G with
  | nil => exact ⟨_,.nil,h⟩
  | weaken _ e ih =>
    obtain ⟨_,p,r⟩ := ih h
    exact ⟨_,p.weaken e,r⟩
  | seq _ _ i j =>
    obtain ⟨_,p,w⟩ := i h
    obtain ⟨_,r,o⟩ := j w
    exact ⟨_,p.seq r,o⟩
  | @op D a b ha hb f =>
    let p := Plan.op (h _ ha) (h _ hb) f
    refine ⟨_,p,?_⟩
    rintro x (hx|⟨d,rfl⟩)
    · rcases Set.mem_insert_iff.mp hx with rfl|e
      · exact Or.inl (Set.mem_insert _ _)
      exact (h _ (Or.inl e)).up p
    exact kc _

theorem noiseBits [NeZero q] (B : Noise.Config) (hq : q ≤ 2^k) (d : Bits G m c)
    (i : ℕ) (hi : i+n*db ≤ m) :
    Build G (rows n (coeffCost B k)) (Vec n Z)
      (fun t => FinitePE.noisePoly B.factors n q B.sigma B.limit (c t) i) := by
  let b (t : S) : Tape m := ⟨c t,d.1 t⟩
  obtain ⟨_,r,y,x,w,l⟩ := RingNet.noisePoly B hq (Set.Subset.refl (src m)) i (n := n) (fun _ => hi)
  have srcK : ∀ a, Known (src m) a → Known G (a ∘ b) := by
    rintro a (⟨j,hj,rfl⟩|⟨v,rfl⟩)
    · exact d.2 j hj
    exact kc v
  obtain ⟨_,s,u⟩ := wirePull b r srcK
  exact ⟨_,s,u _ y,x ∘ b,fun j i => u _ (w j i),fun t => l (b t)⟩

def noise (p : Params) (g : BlockSampler.Factors) : Noise.Config :=
  ⟨p.sigma,g,some p.keyCutoff⟩
def extCost (p : Params) (g : BlockSampler.Factors) :=
  rows p.keyLength (rows p.n (coeffCost (noise p g) (small p)))
def anchorsCost (p : Params) (k : ℕ) :=
  evalCost p+rows p.W (targetCost p+columnCost p k)
def bodyCost (p : Params) (k : ℕ) (g : BlockSampler.Factors) :=
  extCost p g+(anchorsCost p k+checkedCost p+1)+1

include h
theorem extensionNet (g : BlockSampler.Factors) (d : Bits G (extension p*p.n*db) c) :
    Build G (extCost p g) (KeyW p) (fun t => (extensionDraw p g).read (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply collect (sv _ sz)
  intro j D e
  by_cases l : j.val < p.W*p.mB
  · simp only [ite_eq_left l]
    exact Build.ret (fun _ => zc 0)
  simp only [ite_eq_right l]
  apply noiseBits (noise p g) h.qBits (d.up e)
  have a : j.val-p.W*p.mB < extension p := by unfold extension; omega
  have b := Nat.mul_le_mul_right db (Nat.mul_le_mul_right p.n a)
  rw [Nat.succ_mul,Nat.add_mul] at b
  exact b

include L W z
theorem anchorsNet (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G X) (d : Bits G (p.W*columnBits p) c) :
    Build G (anchorsCost p k) (Vec p.W (Col p)) (fun s =>
      (anchors h P (BlockSampler.generated P f z) (K s) (T s) (F s) (X s)).read (c s)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  obtain ⟨_,r,b⟩ := evaluateNet h a zeroCT w G (Set.Subset.refl _)
  apply before r
  unfold anchors
  apply drawFin scol (d.up r.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable r.sub a)
    (sv _ (sv _ (sv _ sz)) r.sub t) b (sKey r.sub x) i D e
  exact before s (preimageNet h L W z y (u.up s.sub))

theorem bodyNet (g : BlockSampler.Factors)
    (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (d : Bits G (keyBits p) c) :
    Build G (bodyCost p k g) (KeyW p) (fun s =>
      keyGen h P g (BlockSampler.generated P f z) (F s) (K s) (T s) (c s)) := by
  simp only [keyGen,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
  apply Build.bind (extensionNet h g (takeBits d (Nat.le_add_right _ _))) sKey
  intro D e v x
  apply Build.bind (anchorsNet h L W z ((publicParser h).stable e a) (sv _ (sv _ (sv _ sz)) e t)
    ((bpParser h).stable e w) x ((dropBits d (n := extension p*p.n*db) rfl).up e)) sKey
  intro E i y l
  exact checkedNet h (sKey i x) l

end
end ExpLUTSaved.KeyNet
