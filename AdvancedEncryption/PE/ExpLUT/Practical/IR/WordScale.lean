import PE.ExpLUT.Practical.IR.WordRaw

/-! Decode actual 16-byte input fields, evaluate the shared scale and table, and specialize all frequencies of an offline launch. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform


open SpectralSampler
variable {P : Profile p} {w : FastWords.Inputs}

def prepared (P : Profile p) : _root_.ExpLUT.LDL.Factors :=
  ⟨fromInt (rawBase P),fromInt (rawAlpha P),fromInt (rawBottom P),fromInt (rawCross P)⟩

theorem assemble_scale {s r g : Q} (hs : s.positive) (hr : r.positive) (hg : g.positive)
    {b gg d t a c : Q}
    (hb : computeQ .minus (computeQ .times s s) (computeQ .times r r) = b)
    (hgg : computeQ .times g g = gg)
    (hd : computeQ .minus b gg = d) (pos : d.positive)
    (ht : computeQ .root d zero = t)
    (hc : computeQ .divide gg.negate t = c)
    (ha : computeQ .plus gg (computeQ .divide (computeQ .times gg gg) d) = a)
    (ca : a.bad = false) (cc : c.bad = false) :
    value (initScale s r g) = some ⟨b,a,t,c⟩ := by
  simp only [initScale,hs,hr,hg,Bool.and_self,ite_true,value,hb,hgg,hd,pos,ht,hc,ha,
    ca,cc,Bool.or_self,Bool.false_eq_true,ite_false]

set_option maxHeartbeats 320000 in
theorem scale_words (loaded : FastWords.Loaded w P) (safe : ScaleRange P) :
    value (initScale (readWord w.sigma) (readWord w.rounding) (readWord w.gadget)) =
      some (prepared P) := by
  obtain ⟨hs,hr,hg,hss,hrr,hgg,hb,hd,hm,ht,ha,hu,hc⟩ := safe
  have xs := Good.read loaded.1
  have xr := Good.read loaded.2.1
  have xg := Good.read loaded.2.2
  have b := (xs.mul xs (fits_pos hss)).minus (xr.mul xr (fits_pos hrr)) (fits_pos hb)
  have g := xg.mul xg (fits_pos hgg)
  have den := b.minus g (fits_pos hd)
  have t := den.root hd.1
  have m := g.mul g (fits_pos hm)
  have a := g.plus (m.divide den hd.1.ne' (fits_pos ht)) (fits_pos ha)
  have he : Fits (rawCross P) := by
    simpa only [Fits,Int.natAbs_neg] using fits_pos hc
  have c := g.neg.divide t hu.1.ne' he
  have out := assemble_scale (xs.positive hs.1) (xr.positive hr.1) (xg.positive hg.1)
    rfl rfl rfl (den.positive hd.1) rfl rfl rfl a.1 c.1
  rw [out]
  have eb := b.encode (canonical_checked _ _) (fits_pos hb)
  have ea := a.encode (canonical_checked _ _) (fits_pos ha)
  have et := t.encode (fun _ => rfl) (fits_pos hu)
  have ec := c.encode (canonical_over _ _) he
  rw [ec,ea,et,eb]
  rfl

def packet (I : Input p) (d : ℕ) (w : FastWords.Inputs) : Parameters :=
  ⟨p.mBar,p.tau,p.n,d,readWord w.sigma,readWord w.rounding,readWord w.gadget,coeff I⟩

def constants (P : Profile p) (d : ℕ) : Constants :=
  ⟨prepared P,fun i => fromPair (rawRoots p.n d i)⟩

theorem ready (v : Parameters) (s : _root_.ExpLUT.LDL.Factors) (t : Buffer)
    (init : value (initScale v.sigma v.rounding v.gadget) = some s)
    (roots : value (RootTable v.length v.depth) = t) :
    value v.setup = some ⟨s,t⟩ := by
  unfold RootTable at roots
  rw [Parameters.setup,value_seq,init,value_seq,value,roots]

theorem init_words (loaded : FastWords.Loaded w P) (safe : ScaleRange P)
    {d : ℕ} (hd : d ≤ 14) (hn : p.n = 2^(d+1)) (I : Input p) :
    value (packet I d w).setup = some (constants P d) :=
  ready (packet I d w) (prepared P) (fun i => fromPair (rawRoots p.n d i))
    (scale_words loaded safe) (table_words hd hn)

theorem slot_words (I : Input p) (P : Profile p) (d : ℕ) (w : FastWords.Inputs) (j : Fin p.n) :
    (packet I d w).slot (constants P d) j = denseSlot P I d j := rfl

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
