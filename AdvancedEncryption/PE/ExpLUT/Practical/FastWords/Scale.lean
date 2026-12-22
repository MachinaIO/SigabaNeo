import PE.ExpLUT.Practical.FastWords.Complex

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

/-- Eight little-endian bytes, selected from the indicated offset. Pair
layout in the header places the high limb first. -/
def load8 (bytes : List (Fin 256)) (off : ℕ) : U :=
  limb ((List.range 8).foldr (fun i w => (bytes[off+i]?.getD 0).val + 256*w) 0)

def loadQ (bytes : List (Fin 256)) := Q.raw (load8 bytes 0) (load8 bytes 8) false

def validBytes (bytes : List (Fin 256)) (z : ℤ) : Prop :=
  bytes.length = 16 ∧ ((load8 bytes 8).val:ℤ) + (2:ℤ)^64 * (load8 bytes 0).val = z

theorem load_good {bytes : List (Fin 256)} {z : ℤ} (h : validBytes bytes z) : Good (loadQ bytes) z := by
  rw [← h.2]
  have ht := make_good (⟨load8 bytes 8,load8 bytes 0⟩ : Mag) false (err := False) id
  simp only [FixedPoint.Limbs.signed,Bool.false_eq_true,ite_false,
    FixedPoint.Limbs.Pair.val,Nat.cast_add,Nat.cast_mul] at ht
  exact ht

structure Inputs where
  sigma : List (Fin 256)
  rounding : List (Fin 256)
  gadget : List (Fin 256)

def Loaded (w : Inputs) (P : Profile p) : Prop :=
  validBytes w.sigma (rawQ p.sigma) ∧ validBytes w.rounding (rawQ P.roundingStd) ∧
    validBytes w.gadget (rawQ P.gadgetStd)

def smallBytes : Inputs :=
  ⟨[132,169,24,0,0,0,0,0,103,74,26,53,122,166,11,191],
   [4,0,0,0,0,0,0,0,0,64,135,22,217,206,247,147],
   [84,18,0,0,0,0,0,0,0,64,135,51,51,51,51,115]⟩

def calendarBytes : Inputs :=
  ⟨[77,66,239,23,0,0,0,0,148,10,113,189,185,127,107,182],
   [4,0,0,0,0,0,0,0,0,64,135,22,217,206,247,147],
   [68,73,0,0,0,0,0,0,0,64,135,138,65,96,229,16]⟩

theorem small_loaded : Loaded smallBytes smallProfile := by unfold Loaded validBytes;decide +kernel
theorem noisy_loaded : Loaded smallBytes noisyProfile := by unfold Loaded validBytes;decide +kernel
theorem calendar_loaded : Loaded calendarBytes calendarProfile := by unfold Loaded validBytes;decide +kernel

structure Scale where
  b : Q
  alpha : Q
  bottom : Q
  cross : Q

def initScale (s r g : Q) : Scale :=
  let b := (s.times s).minus (r.times r)
  let g2 := g.times g
  let d := b.minus g2
  let t := d.sqrt
  ⟨b,g2.plus ((g2.times g2).over d),t,g2.flip.over t⟩

def Clear (q : Q) := ¬q.bad

theorem Good.clearBit {x : Q} {z : ℤ} (h : Good x z) : Clear x := h.clean

def scales (w : Inputs) := initScale (loadQ w.sigma) (loadQ w.rounding) (loadQ w.gadget)

def accepted (s r g : Q) : Prop :=
  let v := initScale s r g
  let d := v.b.minus (g.times g)
  s.positive ∧ r.positive ∧ g.positive ∧ d.positive ∧ Clear v.alpha ∧ Clear v.cross

def initOK (w : Inputs) := accepted (loadQ w.sigma) (loadQ w.rounding) (loadQ w.gadget)

structure ScaleRep (s : Scale) (P : Profile p) : Prop where
  b : Rep s.b (base P)
  alpha : Rep s.alpha (SpectralSampler.alpha P)
  bottom : Rep s.bottom (bottomRoot P)
  cross : Rep s.cross (SpectralSampler.cross P)

theorem fits_pos {z : ℤ} (h : 0 < z ∧ z < 2^128) : FitsZ z := by
  unfold FitsZ limit R FixedPoint.Limbs.radix
  omega

set_option maxHeartbeats 230000 in
theorem scale_general {s r g : Q} (xs : Good s (rawQ p.sigma)) (xr : Good r (rawQ P.roundingStd))
    (xg : Good g (rawQ P.gadgetStd)) (hf : bits P = 64) (h : ScaleRange P) :
    accepted s r g ∧ ScaleRep (initScale s r g) P := by
  simp only [ScaleRange,rawCross,rawBottom,rawD,rawBase,rawAlpha,rawSquare] at h
  obtain ⟨hs,hr,hg,hss,hrr,hgg,hb,hd,hm,ht,ha,hu,hc⟩ := h
  have b := (xs.times xs (fits_pos hss)).minus (xr.times xr (fits_pos hrr)) (fits_pos hb)
  have gg := xg.times xg (fits_pos hgg)
  have den := b.minus gg (fits_pos hd)
  have u := den.sqrt hd.1.le
  have a := gg.plus ((gg.times gg (fits_pos hm)).over den hd.1.ne' (fits_pos ht)) (fits_pos ha)
  have crossOk : FitsZ (rawCross P) := by
    unfold rawCross rawBottom rawD rawBase rawSquare
    have e := fits_pos hc
    simpa only [FitsZ,Int.natAbs_neg] using e
  unfold rawCross rawBottom rawD rawBase rawSquare at crossOk
  have c := gg.flip.over u hu.1.ne' crossOk
  have hbase := read_base hf
  have halpha := read_alpha hf
  have hbot := read_bottom hf
  have hcross := read_cross hf
  simp only [rawCross,rawBottom,rawD,rawBase,rawAlpha,rawSquare] at hbase halpha hbot hcross
  simp only [accepted,initScale]
  exact ⟨⟨xs.pos hs.1,xr.pos hr.1,xg.pos hg.1,den.pos hd.1,a.clearBit,c.clearBit⟩,
    ⟨⟨_,b,hbase⟩,⟨_,a,halpha⟩,⟨_,u,hbot⟩,⟨_,c,hcross⟩⟩⟩

theorem scale_correct {w : Inputs} (hw : Loaded w P) (hf : bits P = 64) (h : ScaleRange P) :
    initOK w ∧ ScaleRep (scales w) P :=
  scale_general (load_good hw.1) (load_good hw.2.1) (load_good hw.2.2) hf h

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
