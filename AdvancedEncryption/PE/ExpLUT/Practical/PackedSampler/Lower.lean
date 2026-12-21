import PE.ExpLUT.Practical.PackedSampler.Factor
import PE.ExpLUT.Practical.PackedSampler.Backing

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Address of a retained PackLower thread. Slots are local to the 256-slot tile. -/
def target (a : ℕ) := a/(M*M)*triangle+tri (a/M%M)+a%M
def used (a : ℕ) := a%M ≤ a/M%M

theorem target_eq (hs : s<tile) (hi : i<M) (hj : j ≤ i) :
    used (squareAddr s i j) ∧ target (squareAddr s i j)=s*triangle+tri i+j ∧
    target (squareAddr s i j)<tile*triangle := by
  obtain ⟨_,h₁,h₂,h₃⟩ := square_range hs hi (hj.trans_lt hi)
  rw [target,used,h₁,h₂,h₃]
  exact ⟨hj,rfl,by rw [add_assoc];exact rect_range hs (triangle_range hi hj)⟩

theorem pack_unique (_ha : a<tile*M*M) (_hb : b<tile*M*M)
    (ua : used a) (ub : used b) (he : target a=target b) : a=b := by
  have h₁ : tri (a/M%M)+a%M<triangle := triangle_range (Nat.mod_lt _ (by decide : 0<M)) ua
  have h₂ : tri (b/M%M)+b%M<triangle := triangle_range (Nat.mod_lt _ (by decide : 0<M)) ub
  simp only [target,add_assoc] at he
  obtain ⟨hs,ht⟩ := rect_inj h₁ h₂ he
  have h : a/M%M=b/M%M := by
    rcases lt_trichotomy (a/M%M) (b/M%M) with h|h|h
    · have := triangle_range h ua;omega
    · exact h
    · have := triangle_range h ub;omega
  rw [h] at ht;unfold M at *;omega

/-- Packed output of all factor blocks. Only the lower triangle is
written, independently of the initial contents of the upper triangle. -/
def packed (ms : Master) : Buffer :=
  Function.extend (lowerAddr (p:=calendar)) (fun t => write
    (factorBlock (cache ms) t.1 (fun _ _ => c0) t.2.val.1 t.2.val.2))
      (fun _ => write c0)

def streamed (ms : Master) (resident s i j : ℕ) :=
  let addr := s%tile*triangle+tri i+j
  let cursor := tileBase s*triangle
  FastWords.read (select (backing resident (packed ms)) (loc resident cursor (tile*triangle) addr))

variable {ms : Master}

theorem packed_eq (h : MasterOf ms I) : packed ms =
    lowerBuffer calendar calendarBytes (trapBuffer 14 I.T) := by
  unfold packed lowerBuffer
  refine congrArg (fun f => Function.extend (lowerAddr (p:=calendar)) f (fun _ => write c0)) ?_
  funext t
  exact congrArg write (factor_eq h t.1 _ _ _ t.2.property)

theorem streamed_eq (h : MasterOf ms I) (resident : ℕ) (s : Coeff)
    (i j : Fin M) (hj : j ≤ i) :
    streamed ms resident s i j =
    lowerLoad (p:=calendar) (lowerBuffer calendar calendarBytes (trapBuffer 14 I.T)) s i j := by
  have ha : tri i.val+j.val<triangle := triangle_range i.isLt hj
  have hu := rect_range (Nat.mod_lt s.val (by decide : 0<tile)) ha
  rw [← Nat.add_assoc] at hu
  rw [streamed,sequential_copy _ _ _ hu,packed_eq h,
    show tileBase s*triangle+(s.val%tile*triangle+tri i.val+j.val) =
      s.val*triangle+tri i.val+j.val by unfold tileBase tile triangle;omega]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
