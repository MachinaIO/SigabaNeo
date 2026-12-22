import PE.ExpLUT.Practical.CircuitUniformEncrypt

/-! Combine the output components, keeping the partially encrypted rows in
the accumulated wire context during companion production. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

variable {K : S → PK p} {s : S → Big p} {x : S → Attr p} {b : Sig S} {E : S → CT p}

def bodyCost (p : Params) :=
  p.mB*firstCost p + msgCost p + m p*helperCost p + helpers p*helperCost p +
    p.ell*m p*topCost p + companions p*companionCost p

include h
def encryptPlan (hk : PublicW p G K) (hs : Wide p G s) (he : CipherW p G E)
    (hx : Vec p.ell Index G x) (hb : Known G b) :
    Σ H, Plan G H (bodyCost p) ×'
      CipherW p H (fun t => encrypt (K t) (x t) (b t) (s t) (E t)) := by
  let out (t : S) := encrypt (K t) (x t) (b t) (s t) (E t)
  let front (t : S) : CT p :=
    ((E t).1,(E t).2.1,(E t).2.2.1,(out t).2.2.2.1,(out t).2.2.2.2.1,(E t).2.2.2.2.2)
  obtain ⟨_,a,wa⟩ := vector (sv _ sz) (x := fun t => (out t).1)
    (fun i => first h hk hs he x b i)
  obtain ⟨_,d,wd⟩ := msg h hk hs he x hb _ a.sub
  have ad := a.seq d
  obtain ⟨_,j,wj⟩ := vector (sv _ sz) (x := fun t => (out t).2.2.1)
    (fun i _ e => init h hk hs he x b i _ (ad.sub.trans e))
  have adj := ad.seq j
  obtain ⟨_,l,wl⟩ := vector (sv _ sz) (x := fun t => (out t).2.2.2.1)
    (fun i _ e => helper h hk hs he x b i _ (adj.sub.trans e))
  have adjl := adj.seq l
  obtain ⟨D,u,wu⟩ := vector (sv _ sz) (x := fun t => (out t).2.2.2.2.1)
    (fun i _ e => top h hk hs he hx b i _ (adjl.sub.trans e))
  have all := adjl.seq u
  have we := (cipherParser h).stable all.sub he
  have wf : CipherW p D front :=
    ⟨we.1,we.2.1,we.2.2.1,sv _ (sv _ sz) u.sub wl,wu,we.2.2.2.2.2⟩
  have wk := (publicParser h).stable all.sub hk
  have ws := sv _ sz all.sub hs
  have wc (i : Fin (companions p)) : PolyPlan D (companionCost p) (fun t =>
      (out t).2.2.2.2.2 i) := companion h wk ws we wf i
  obtain ⟨_,r,wr⟩ := vector (sv _ sz) (x := fun t => (out t).2.2.2.2.2) wc
  have ur := u.seq r
  have lur := l.seq ur
  have jlur := j.seq lur
  exact ⟨_,all.seq r,sv _ (sv _ sz) (d.seq jlur).sub wa,sv _ sz jlur.sub wd,
    sv _ (sv _ sz) lur.sub wj,sv _ (sv _ sz) ur.sub wl,sv _ (sv _ sz) r.sub wu,wr⟩

end
end ExpLUTSaved.Uniform.EncNet
