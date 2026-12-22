import PE.ExpLUT.Practical.IR.WordSuccess
import PE.ExpLUT.Practical.IR.ScaleCode
import PE.ExpLUT.Practical.FastWords.Scale
import PE.ExpLUT.Practical.FastWords.Roots

/-! Canonical encodings of all clean limb values, with a separate zero square root case. -/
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
open FixedPoint.Limbs


/-- Negative zero is not a canonical encoding. -/
def Canon (x : Q) := x.abs = 0 → x.neg = false

variable {x y : Q} {z : FastWords.Q} {a : ℤ}

theorem canonical_checked (v : ℤ) (b : Bool) : Canon (checked v b) := by
  intro h
  have cut : (checked v b).abs = v.natAbs % (radixQ*radixQ) := by
    change (v.natAbs/radixQ%radixQ)*radixQ+v.natAbs%radixQ = _
    unfold radixQ _root_.ExpLUT.LDL.radix
    omega
  rw [cut] at h
  simp only [_root_.ExpLUT.LDL.checked,Q.raw,decide_eq_false (show ¬(v < 0 ∧ v.natAbs %
    (_root_.ExpLUT.LDL.radix * _root_.ExpLUT.LDL.radix) ≠ 0) from fun a => a.2 h)]

theorem canon_negate (w : Q) : Canon w.negate := by
  intro h
  change w.abs = 0 at h
  simp [Q.negate,h]

theorem equal_canonical (hx : Canon x) (hy : Canon y) (val : x.num = y.num)
    (ok : x.bad = y.bad) : x = y := by
  have eq : x.abs = y.abs := by rw [← abs_num,← abs_num,val]
  have sign : x.neg = y.neg := by
    by_cases e : x.abs = 0
    · rw [hx e,hy (eq.symm.trans e)]
    simp only [Q.num,← eq] at val
    split at val <;> split at val <;> first | omega | simp_all
  obtain ⟨h,l,s,b⟩ := x
  obtain ⟨i,k,t,c⟩ := y
  simp only [Q.abs] at eq
  have hb := l.isLt
  have hc := k.isLt
  unfold _root_.ExpLUT.LDL.radix at eq hb hc
  have h₁ : h = i := Fin.ext (by omega)
  have h₂ : l = k := Fin.ext (by omega)
  dsimp only at sign ok
  rw [h₁,h₂,sign,ok]

theorem Lift.word (h : Lift x z) (c : Canon x) (a : ℤ)
    (r : FastWords.Rep z (decode 64 a)) : x = fromInt a := by
  have g := r.good
  have z' := lift_good g
  obtain ⟨ok,v⟩ := h g.clean
  obtain ⟨ok',v'⟩ := z' g.clean
  exact equal_canonical c (canonical_checked _ _) (v.trans v'.symm) (ok.trans ok'.symm)

theorem Lift.zero_root (h : Lift x z) (c : Canon x) :
    Lift (computeQ .root x zero) z.sqrt := by
  intro ok
  change ¬(z.bad ∨ z.neg = true) at ok
  obtain ⟨clear,sg⟩ := not_or.mp ok
  have sign := Bool.eq_false_iff.mpr sg
  have val := h clear
  by_cases nz : z.mag.val = 0
  · have e : x.abs = 0 := by rw [← abs_num,val.2,abs_val,nz]
    have he : z.val = 0 := by simp [FastWords.Q.val,signed,sign,nz]
    have hg : FastWords.Good z 0 := ⟨clear,fun _ => sign,he⟩
    rw [(hg.sqrt le_rfl).val]
    simp only [computeQ,e,c e,val.1]
    exact ⟨rfl,rfl⟩
  exact h.sqrt ⟨clear,sign,nz⟩ ok

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
