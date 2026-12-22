import PE.ExpLUT.Practical.CircuitUniformFactorKey
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Rotation Spectrum rootW init pins parse coins bits body body_correct install FrameP Pins)

open Param (Network)
open FinitePE ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.KeyNet (input)
open Batch.Rows (probe one flags budget size row piece cutFits ext)
variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : BlockSampler.Initialized J.profile f)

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

def probes : Network (Header.wire (J := J)) (size p) (input h).bits (budget h a J.data.precision) (fun d => flags (J := d.rot.pack) h a (d.rot.ok d.z)) := by
  let m := size p
  let n := (input h).bits
  let S := FrameP (Header J) m n
  have root := Header.roots J m n
  have bank := Header.first J m n
  have ww := KeyNet.widths h z
  obtain ⟨D,l,o,t,b,et⟩ := parse (m := m) (Header.wire (J := J)) (keyInput h)
  obtain ⟨E,r,c,y,d,ey⟩ := KeyNet.Indexed.slots h a (ColumnRetry.region p 1) 4
    ((coins Header.wire).trans l.sub)
  have v := (keyInput h).stable r.sub b
  obtain ⟨G,e,g⟩ := evaluateNet h v.1.1 zeroCT v.2 E (Sub.refl _)
  let F := Erased.mk (fun (i : Fin p.W) (s : S) => probe (J := s.1.rot.pack) h a (s.1.rot.ok s.1.z) s.2.2.val s.2.1.val i)
  have st (i : Fin p.W) (T : Ctx S) (u : G ≼ₛ T) :
      Σ H, Plan T H (piece p J.data.precision) ×' Known H (F.out i) := by
    obtain ⟨A,j,k⟩ := targetNet h ((publicParser h).stable e.sub v.1.1)
      (sv _ (sv _ (sv _ sz)) e.sub v.1.2) g
      (sKey e.sub (KeyNet.Indexed.inflate d)) i T u
    have inc := ((((l.sub.trans r.sub).trans e.sub).trans u).trans j.sub)
    have coin := KeyNet.Indexed.sliced ((coins Header.wire).trans inc) _ (cutFits i)
    obtain ⟨B,q,f₁,_⟩ := Retry.check h (preimageR h ww.1 ww.2 (fun t : S => t.1.z) (fun t : S => t.1.rot.limits h z) (bank.inc inc)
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
      (fun y v => one (J := s.1.rot.pack) h (s.1.rot.ok s.1.z) y v i (Extension.slice s.2.1.val (ColumnRetry.start p 1 i 0) (columnBits p)))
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

end ExpLUTSaved.Uniform.Variable
