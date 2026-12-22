import PE.ExpLUT.Practical.CircuitKeyResidual

/-! The GPV schedule is read in order. Each conditional draw consumes
one physical width-sized block, using all preceding selected digits. -/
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
  (z : BlockSampler.Initialized P f)

def growth (p : Params) (k : ℕ) := 2*k+p.digitsPerLimb+135
theorem grows : outK (stepWidth p k m) k ≤ m+growth p k := by
  unfold outK offsetK bitsK widthK stepWidth remWidth remMax liftWidth growth
  omega

theorem writeNet {v : S → ℤ} (w : DrawW p m G Y)
    (b : I (outK (stepWidth p k m) k) G v) (e : GPV.Event p) :
    DrawW p (m+growth p k) G (fun t => GPV.write e (Y t) (v t)) := by
  obtain ⟨i,j,l⟩ := e
  have d := b.expand grows
  have a (r s) := (w.1 r s).expand (Nat.le_add_right _ (growth p k))
  have g (r s t) := (w.2 r s t).expand (Nat.le_add_right _ (growth p k))
  by_cases hl : l.val = 0
  · refine ⟨?_,by simp only [GPV.write,ite_eq_left hl]; exact g⟩
    intro r s
    by_cases h1 : r = i
    · subst r
      by_cases h2 : s = j
      · subst s; simp only [GPV.write,ite_eq_left hl,Function.update_self]; exact d
      simp only [GPV.write,ite_eq_left hl,Function.update_self,Function.update_of_ne h2]
      exact a i s
    simp only [GPV.write,ite_eq_left hl,Function.update_of_ne h1]; exact a r s
  refine ⟨by simp only [GPV.write,ite_eq_right hl]; exact a,?_⟩
  intro r s t
  by_cases h1 : r = i
  · subst r
    by_cases h2 : s = l
    · subst s
      by_cases h3 : t = j
      · subst t; simp only [GPV.write,ite_eq_right hl,Function.update_self]; exact d
      simp only [GPV.write,ite_eq_right hl,Function.update_self,Function.update_of_ne h3]
      exact g i l t
    simp only [GPV.write,ite_eq_right hl,Function.update_self,Function.update_of_ne h2]
    exact g i s t
  simp only [GPV.write,ite_eq_right hl,Function.update_of_ne h1]; exact g r s t

theorem takeBits (d : Bits G m c) (l : n ≤ m) : Bits G n (fun t => (c t).take n) := by
  simpa using d.slice 0 n (by omega)
theorem dropBits (d : Bits G m c) (l : n+r = m) : Bits G r (fun t => (c t).drop n) := by
  refine ⟨fun t => by rw [List.length_drop,d.1]; omega,?_⟩
  intro i hi
  simpa only [List.getElem?_drop] using d.2 (n+i) (by omega)

theorem padBuild {W : Ctx S → (S → α) → Prop} {x : S → Option α}
    (p : Build G u W x) (l : u ≤ v) : Build G v W x := by
  obtain ⟨_,r,h⟩ := p
  exact ⟨_,r.weaken l,h⟩
theorem before {W : Ctx S → (S → α) → Prop} {x : S → Option α}
    (p : Plan G H u) (l : Build H v W x) : Build G (u+v) W x := by
  obtain ⟨_,r,h⟩ := l
  exact ⟨_,p.seq r,h⟩

def oneCost (p : Params) (k m : ℕ) :=
  centerG p k m + sampleK (stepWidth p k m) k

theorem oneMono (e : m ≤ n) : oneCost p k m ≤ oneCost p k n := by
  dsimp only [oneCost,sampleK,coordK,baseCost,offsetK,outK,stepWidth,centerG,remCost,
    remWidth,remMax,liftCost,liftWidth,mulWeight,sumI,addI,diffI,subN,quoI,
    binaryI,divN,bitN,cmpN,mulI,toMod]
  gcongr

include h L W z
theorem eventNet (v : Narrow p G V) (w : DrawW p m G Y) (e : GPV.Event p)
    (d : Bits G FiniteSampler.width c) :
    Build G (oneCost p k m) (I (outK (stepWidth p k m) k))
      (fun t => FiniteSampler.sample ((BlockSampler.generated P f z).gadget (V t) e (Y t)) (c t)) := by
  obtain ⟨_,r,a⟩ := gpvCenter h L W v w e G (Set.Subset.refl _)
  let B : CDT.Params := ⟨0,BlockSampler.gadgetSigma P e,f⟩
  exact before r (sampleNet B (L.digit e) a (d.up r.sub) (fun t => z.gadget (V t) e (Y t)))

theorem stepsNet (v : Narrow p G V) (w : DrawW p m G Y)
    (es : List (GPV.Event p)) (d : Bits G (FiniteSampler.width*es.length) c)
    (l : m+es.length*growth p k = n) :
    Build G (es.length*(oneCost p k n+1)) (DrawW p n)
      (fun t => (FiniteSampler.steps (BlockSampler.generated P f z) (V t) es (Y t)).read (c t)) := by
  induction es generalizing G m Y c with
  | nil =>
    simp only [List.length_nil,zero_mul,add_zero] at l
    subst n
    exact Build.ret w
  | cons e es ih =>
    let a := FiniteSampler.width
    let b := a*es.length
    have len : a+b = FiniteSampler.width*(e::es).length := by
      rw [List.length_cons,Nat.mul_succ]; exact Nat.add_comm _ _
    have le : m ≤ n := by omega
    have p1 := padBuild (eventNet h L W z v w e (takeBits d (n := a) (by omega)))
      (oneMono le)
    simp only [FiniteSampler.steps,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead]
    rw [List.length_cons,Nat.succ_mul,show es.length*(oneCost p k n+1)+(oneCost p k n+1) =
      oneCost p k n+es.length*(oneCost p k n+1)+1 by omega]
    apply Build.bind p1 sd
    intro D g u a1
    rw [List.length_cons,Nat.succ_mul] at l
    exact ih (sv _ sz g v) (writeNet (sd g w) a1 e) ((dropBits d len).up g) (by omega)

def transcriptWidth (p : Params) (k : ℕ) := p.n*p.tau*growth p k
def stepsCost (p : Params) (k : ℕ) := p.n*p.tau*(oneCost p k (transcriptWidth p k)+1)

theorem transcriptNet (v : Narrow p G V)
    (d : Bits G (FiniteSampler.width*(GPV.schedule p).length) c) :
    Build G (stepsCost p k) (DrawW p (transcriptWidth p k))
      (fun t => (FiniteSampler.steps (BlockSampler.generated P f z)
        (V t) (GPV.schedule p) ⟨0,0⟩).read (c t)) := by
  have a : DrawW p 0 G (fun _ => ⟨0,0⟩) :=
    ⟨fun _ _ => iconst 0 (by decide),fun _ _ _ => iconst 0 (by decide)⟩
  have y := stepsNet h L W z v a (GPV.schedule p) d (n := transcriptWidth p k)
    (by rw [zero_add,GPV.schedule_length h.alg]; rfl)
  rw [GPV.schedule_length h.alg] at y
  exact y

end
end ExpLUTSaved.KeyNet
