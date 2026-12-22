import PE.ExpLUT.Practical.PackedSampler.Engine

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def Clear {α : Type} (ok : α → Prop) := ∀ order, sticky ok false order = false

variable {ms : Master}

theorem checked_trap (h : MasterOf ms I) (hc : Certificate I) (b : ℕ) :
    Clear fun idx : Fin (height b*N) =>
      (forwardTrap ms b idx).valid ∧ storeOK (forwardTrap ms b idx) := by
  apply sticky_success
  intro idx
  have hn := idx.isLt
  have hr : b+idx.val/N<M*K := by unfold N height M K at *;omega
  let i : Fin M := ⟨(b+idx.val/N)/K,by unfold M K at *;omega⟩
  let j : Fin K := ⟨(b+idx.val/N)%K,Nat.mod_lt _ (by decide)⟩
  let s : Coeff := ⟨idx.val%N,Nat.mod_lt _ (by decide)⟩
  have ha : i.val*K+j.val = b+idx.val/N := Nat.div_add_mod' _ K
  have ht := trap_row h i j s (b:=b) (by rw [ha];exact Nat.le_add_right _ _)
  rw [ha,Nat.add_sub_cancel_left,show s.val=idx.val%N from rfl,Nat.div_add_mod'] at ht
  rw [ht]
  exact ⟨(hc.packedTrap s j i).1,hc.packedTrap s j i⟩

def pivotOK (ms : Master) (base : ℕ) (z : ℕ → Square) (q : Fin tile × Fin M) :=
  GoodPivot (iterate (initSquare (cache ms) (base+q.1.val) (z q.1.val)) 0 q.2.val) q.2.val M

def packOK (ms : Master) (base : ℕ) (z : ℕ → Square) (x : Fin (tile*M*M)) :=
  let s := x.val/(M*M)
  used x → storeOK (factorBlock (cache ms) (base+s) (z s) (x.val/M%M) (x.val%M))

theorem checked_factor (h : MasterOf ms I) (hc : Certificate I) (hb : b<128)
    (z : ℕ → Square) :
    Clear (pivotOK ms (b*tile) z) ∧ Clear (packOK ms (b*tile) z) := by
  constructor <;> apply sticky_success
  · rintro ⟨s,k⟩
    have hs := s.isLt
    exact (factor_valid h hc ⟨b*tile+s.val,by unfold tile N at *;omega⟩ (z s)).2.1 k k.isLt
  · intro x hx
    have hs := x.isLt
    exact (factor_valid h hc ⟨b*tile+x.val/(M*M),by unfold tile M N at *;omega⟩
      (z (x.val/(M*M)))).2.2 ⟨x.val/M%M,Nat.mod_lt _ (by decide)⟩
      ⟨x.val%M,Nat.mod_lt _ (by decide)⟩ hx

theorem packed_write (h : MasterOf ms I) (s : Coeff) (i j : Fin M) (hj : j ≤ i) (z : Square) :
    let x := squareAddr (s.val%tile) i j
    packed ms (tileBase s*triangle+target x) = write (factorBlock (cache ms) s z i j) := by
  let t : Fin calendar.n × {p : Fin calendar.mBar × Fin calendar.mBar // p.2 ≤ p.1} :=
    (s,⟨(i,j),hj⟩)
  dsimp only
  rw [(target_eq (Nat.mod_lt _ (by decide : 0<tile)) i.isLt hj).2.1]
  have he : tileBase s*triangle+(s.val%tile*triangle+tri i.val+j.val) =
      lowerAddr (p:=calendar) t := by
    change _ = s.val*triangle+tri i.val+j.val
    unfold tileBase tile triangle;omega
  rw [he,packed_eq h,lowerBuffer,lower_inj.extend_apply,factor_eq h s z i j hj];rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
