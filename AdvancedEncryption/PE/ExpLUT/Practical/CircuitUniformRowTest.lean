import PE.ExpLUT.Practical.CircuitUniformNetwork
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 240000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open FinitePE ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.KeyNet (input)
open Batch.Rows (probe one flags budget size row piece cutFits ext)
variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : BlockSampler.Initialized J.profile f)

noncomputable def Rotation.pack (d : Rotation J) : InputData p where
  data := { J.data with roots := d.point }
  spec := Erased.mk d.profile
  threshold := 0
  exceptions := p.mBar
  covers := Precision.unconditional _
  valid := by
    rw [Erased.out_mk]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,J.cert.base,J.cert.alpha,
      J.cert.cross,J.cert.bottom,J.cert.seed,J.cert.rounding,J.cert.digit⟩

theorem Rotation.compat (d : Rotation J) : d.pack.profile = d.profile := by
  rw [InputData.eq,pack,Erased.out_mk]

theorem Rotation.ok (d : Rotation J) (z : BlockSampler.Initialized J.profile f) :
    BlockSampler.Initialized d.pack.profile f := d.compat.symm ▸ d.valid z

theorem Rotation.gen (d : Rotation J) (z : BlockSampler.Initialized J.profile f) :
    BlockSampler.generated d.pack.profile f (d.ok z) = BlockSampler.generated J.profile f z := by
  have e {P : Profile p} (y : BlockSampler.Initialized P f) (b : P = d.profile) :
      BlockSampler.generated P f y = BlockSampler.generated J.profile f z := by
    cases b; rfl
  exact e _ d.compat

private theorem bindFlag {α β γ : Type} (x : Option α) (y : Option β)
    (f : α → β → Option γ) (a : α) (b : β)
    (hx : x.isSome → x = some a) (hy : y.isSome → y = some b) :
    (x.bind fun u => y.bind (f u)).isSome =
      (x.isSome && (y.isSome && (f a b).isSome)) := by
  by_cases e : x.isSome
  · rw [hx e]
    by_cases g : y.isSome
    · rw [hy g]; rfl
    · rw [Option.not_isSome_iff_eq_none.mp g]; rfl
  · rw [Option.not_isSome_iff_eq_none.mp e]; rfl

def probes : Network (Rotation.wire (J := J)) (size p) (input h).bits (budget h a J.data.precision) (fun d => flags (J := d.pack) h a (d.ok z)) := by
  let m := size p
  let n := (input h).bits
  let S := FrameP (Rotation J) m n
  have root : Spectrum J.data.precision (init m n Rotation.wire) (fun t : S => t.1) :=
    rootW (Nat.le_add_right _ _) (pins Rotation.wire)
  have ww := KeyNet.widths h z
  obtain ⟨D,l,o,t,b,et⟩ := parse (m := m) (Rotation.wire (J := J)) (keyInput h)
  obtain ⟨E,r,c,y,d,ey⟩ := KeyNet.Indexed.slots h a (ColumnRetry.region p 1) 4
    ((coins Rotation.wire).trans l.sub)
  have v := (keyInput h).stable r.sub b
  obtain ⟨G,e,g⟩ := evaluateNet h v.1.1 zeroCT v.2 E (Sub.refl _)
  let F := Erased.mk (fun (i : Fin p.W) (s : S) => probe (J := s.1.pack) h a (s.1.ok z) s.2.2.val s.2.1.val i)
  have st (i : Fin p.W) (T : Ctx S) (u : G ≼ₛ T) :
      Σ H, Plan T H (piece p J.data.precision) ×' Known H (F.out i) := by
    obtain ⟨A,j,k⟩ := targetNet h ((publicParser h).stable e.sub v.1.1)
      (sv _ (sv _ (sv _ sz)) e.sub v.1.2) g
      (sKey e.sub (KeyNet.Indexed.inflate d)) i T u
    have inc := ((((l.sub.trans r.sub).trans e.sub).trans u).trans j.sub)
    have coin := KeyNet.Indexed.sliced ((coins Rotation.wire).trans inc) _ (cutFits i)
    obtain ⟨B,q,f₁,_⟩ := Retry.check h (preimageR h ww.1 ww.2 z (fun t : S => t.1.limits h z)
      (root.inc inc) k coin)
    have inc' := ((e.sub.trans u).trans j.sub).trans q.sub
    obtain ⟨C,x,f₂⟩ := gate (c.inc inc') f₁ (· && ·)
    obtain ⟨_,w,f₃⟩ := gate (o.inc ((r.sub.trans inc').trans x.sub)) f₂ (· && ·)
    refine ⟨_,((j.seq q).seq x).seq w,?_⟩
    convert f₃ using 1
    apply congrArg (Known _)
    funext s
    simp only [F,Erased.out_mk]
    have k' := bindFlag ((input h).get s.2.2.val) (ext p a 1 s.2.1.val)
      (fun y v => one (J := s.1.pack) h (s.1.ok z) y v i (Extension.slice s.2.1.val (ColumnRetry.start p 1 i 0) (columnBits p)))
        (t s) (y s) (et s) (ey s)
    unfold probe
    refine k'.trans ?_
    unfold one
    rw [Rotation.gen,Rotation.compat]
    rfl
  obtain ⟨H,q,bits⟩ := many (fun i D => Known D (F.out i)) (fun _ _ _ u b => b.inc u) st
  refine ⟨H,((l.seq r).seq e).seq q,fun i => ?_⟩
  by_cases h' : row p i.val < p.W
  · simp only [flags,dite_eq_left h']
    have w := bits ⟨_,h'⟩
    simp only [F,Erased.out_mk] at w
    exact w
  · simp only [flags,dite_eq_right h']
    exact kc false

end ExpLUTSaved.Uniform.Param
