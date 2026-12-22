import PE.ExpLUT.Practical.CircuitUniformProjectedProgram
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors}

open Batch.Rows (Elem ext row row_pos pos size piece cutFits)
open Param (Network FrameP)
open Cslib.Probability
variable (a : Extension.Profile) (z : BlockSampler.Initialized J.profile f)

noncomputable def one (t : Fields p) (v : Elem p) (i : Fin p.W)
    (c : BitString (columnBits p)) : Option (Column p) :=
  let _ : NeZero p.q := ⟨h.hq.ne'⟩
  ColumnRetry.check ((FiniteSampler.column
    (target t.1.1 t.1.2 (projection t.2) (Extension.inflate p v) i)
      J.profile (generated J.profile f z)).read (List.ofFn c))

noncomputable def probe (x w : List Bool) (i : Fin p.W) :=
  (((input h).get x).bind fun t => (ext p a 1 w).bind fun v =>
    one h z t v i (Extension.slice w (ColumnRetry.start p 1 i 0) (columnBits p))).isSome

noncomputable def flags : Batch.Flags (size p) := fun x w k =>
  if l : row p k.val < p.W then probe h a z x w ⟨_,l⟩ else false

theorem flags_pos (x w : List Bool) (i : Fin p.W) (b : Fin (columnBits p)) :
    flags h a z x w (pos i b) = probe h a z x w i := by
  simp only [flags,row_pos,dite_eq_left i.isLt]

def testBudget (h : FinitePE.Fits p) (a : Extension.Profile) (k : ℕ) :=
  pkRead p+p.mBar*(p.tau*qRead p)+regCost p+verifyCost (input h).bits+
    KeyNet.Indexed.extCost p (KeyNet.Indexed.span a) 4+p.W*piece p k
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

def probes : Network (Header.wire (J := J)) (size p) (input h).bits (testBudget h a J.data.precision) (fun d => flags (J := d.rot.pack) h a (d.rot.ok d.z)) := by
  let m := size p
  let n := (input h).bits
  let S := FrameP (Header J) m n
  have root := Header.roots J m n
  have bank := Header.first J m n
  have ww := KeyNet.widths h z
  obtain ⟨D,l,o,t,b,et⟩ := Param.parse (m := m) (Header.wire (J := J)) ((masterParser h).prod (regParser h))
  obtain ⟨E,r,c,y,d,ey⟩ := KeyNet.Indexed.slots h a (ColumnRetry.region p 1) 4
    ((Param.coins Header.wire).trans l.sub)
  have v := ((masterParser h).prod (regParser h)).stable r.sub b
  have g := restoreBox v.2.2.2
  let F := Erased.mk (fun (i : Fin p.W) (s : S) => probe (J := s.1.rot.pack) h a (s.1.rot.ok s.1.z) s.2.2.val s.2.1.val i)
  have st (i : Fin p.W) (T : Ctx S) (u : E ≼ₛ T) :
      Σ H, Plan T H (piece p J.data.precision) ×' Known H (F.out i) := by
    obtain ⟨A,j,k⟩ := EndKey.targetNet h v.1.1 v.1.2 g (KeyNet.Indexed.inflate d) i T u
    have inc := (((l.sub.trans r.sub).trans u).trans j.sub)
    have coin := KeyNet.Indexed.sliced ((Param.coins Header.wire).trans inc) _ (cutFits i)
    obtain ⟨B,q,f₁,_⟩ := Retry.check h (Variable.preimageR h ww.1 ww.2 (fun t : S => t.1.z) (fun t : S => t.1.rot.limits h z) (bank.inc inc)
      (root.inc inc) k coin)
    have inc' := (u.trans j.sub).trans q.sub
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
  refine ⟨H,(l.seq r).seq q,fun i => ?_⟩
  by_cases h' : row p i.val < p.W
  · simp only [flags,dite_eq_left h']
    have w := bits ⟨_,h'⟩
    simp only [F,Erased.out_mk] at w
    exact w
  · simp only [flags,dite_eq_right h']
    exact kc false

end EndKey
end ExpLUTSaved.Uniform.Depth
