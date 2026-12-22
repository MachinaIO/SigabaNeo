import PE.ExpLUT.Practical.CircuitUniformGeometry

/-! Test a whole column using the decoded program, the selected extension,
the actual target, the fixed-tape preimage sampler and the rejection check.
All columns share the input parser, extension and program evaluation. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.EncNet (Frame)
open ExpLUTSaved.KeyNet (input)
open Batch.Indexed (front)
namespace Rows
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

abbrev Fields (p : Params) := (PK p × Trap p) × BP p
abbrev Elem (p : Params) := Fin (Extension.slots p) → ZMod p.q

noncomputable def ext (p : Params) (a : Extension.Profile) (r : ℕ) (w : List Bool) :=
  (Extension.indexed a (Extension.encode p) (Extension.slots p) (ColumnRetry.region p r) 4 w).1

noncomputable def one (t : Fields p) (v : Elem p) (i : Fin p.W)
    (c : BitString (columnBits p)) : Option (Column p) :=
  let _ : NeZero p.q := ⟨h.hq.ne'⟩
  ColumnRetry.check ((FiniteSampler.column
    (target t.1.1 t.1.2 t.2 (Extension.inflate p v) i)
      J.profile (generated J.profile f z)).read (List.ofFn c))

noncomputable def probe (x w : List Bool) (i : Fin p.W) :=
  (((input h).get x).bind fun t => (ext p a 1 w).bind fun v =>
    one h z t v i (Extension.slice w (ColumnRetry.start p 1 i 0) (columnBits p))).isSome

noncomputable def flags : Flags (size p) := fun x w k =>
  if l : row p k.val < p.W then probe h a z x w ⟨_,l⟩ else false

theorem flags_pos (x w : List Bool) (i : Fin p.W) (b : Fin (columnBits p)) :
    flags h a z x w (pos i b) = probe h a z x w i := by
  simp only [flags,row_pos,dite_eq_left i.isLt]

def readCost (h : FinitePE.Fits p) :=
  pkRead p+p.mBar*(p.tau*qRead p)+bpRead p+verifyCost (input h).bits

def piece (p : Params) (k : ℕ) :=
  targetCost p+(columnCost p k+checkCost p p.mB+1)+1+1

def budget (h : FinitePE.Fits p) (a : Extension.Profile) (k : ℕ) :=
  readCost h+KeyNet.Indexed.extCost p (KeyNet.Indexed.span a) 4+evalCost p+
    p.W*piece p k

theorem cutFits (i : Fin p.W) :
    ColumnRetry.start p 1 i 0 + columnBits p ≤ size p := by
  have e := ColumnRetry.start_end 1 i 0
  rw [reg_eq,mul_one,Fin.val_zero] at e
  rw [size_eq]
  unfold front
  omega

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

def probes : Network (size p) (input h).bits (budget h a J.data.precision) (flags h a z) := by
  let m := size p
  let n := (input h).bits
  let S := Frame m n
  have ww := KeyNet.widths h z
  obtain ⟨D,l,o,t,b,et⟩ := EncNet.parse (m := m) (keyInput h)
  obtain ⟨E,r,c,y,d,ey⟩ := KeyNet.Indexed.slots h a (ColumnRetry.region p 1) 4
    (tapeBits l.sub)
  have v := (keyInput h).stable r.sub b
  obtain ⟨G,e,g⟩ := evaluateNet h v.1.1 zeroCT v.2 E (Sub.refl _)
  let F := Erased.mk (fun (i : Fin p.W) (s : S) => probe h a z s.2.val s.1.val i)
  have st (i : Fin p.W) (T : Ctx S) (u : G ≼ₛ T) :
      Σ H, Plan T H (piece p J.data.precision) ×' Known H (F.out i) := by
    obtain ⟨A,j,k⟩ := targetNet h ((publicParser h).stable e.sub v.1.1)
      (sv _ (sv _ (sv _ sz)) e.sub v.1.2) g
      (sKey e.sub (KeyNet.Indexed.inflate d)) i T u
    have inc := ((((l.sub.trans r.sub).trans e.sub).trans u).trans j.sub)
    have coin := KeyNet.Indexed.sliced (tapeBits inc) _ (cutFits i)
    obtain ⟨B,q,f₁,_⟩ := Retry.check h (preimageNet h ww.1 ww.2 z k coin)
    have inc' := ((e.sub.trans u).trans j.sub).trans q.sub
    obtain ⟨C,x,f₂⟩ := gate (c.inc inc') f₁ (· && ·)
    obtain ⟨_,w,f₃⟩ := gate (o.inc ((r.sub.trans inc').trans x.sub)) f₂ (· && ·)
    refine ⟨_,((j.seq q).seq x).seq w,?_⟩
    convert f₃ using 1
    apply congrArg (Known _)
    funext s
    simp only [F,Erased.out_mk]
    exact bindFlag ((input h).get s.2.val) (ext p a 1 s.1.val)
      (fun y v => one h z y v i (Extension.slice s.1.val (ColumnRetry.start p 1 i 0) (columnBits p)))
        (t s) (y s) (et s) (ey s)
  obtain ⟨H,q,bits⟩ := many (fun i D => Known D (F.out i)) (fun _ _ _ u b => b.inc u) st
  refine ⟨H,((l.seq r).seq e).seq q,fun i => ?_⟩
  by_cases h' : row p i.val < p.W
  · simp only [flags,dite_eq_left h']
    have w := bits ⟨_,h'⟩
    simp only [F,Erased.out_mk] at w
    exact w
  · simp only [flags,dite_eq_right h']
    exact kc false

end Rows
end ExpLUTSaved.Uniform.Batch
