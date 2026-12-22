import PE.ExpLUT.Practical.CircuitFast.Family
import PE.ExpLUT.Practical.Source.ExactCap.Profiles

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Guard
open Source Source.ExactCap
variable {p : Params}

/-- Public budgets, fixed before instantiating any input wires. -/
def IntNet (x : Trap p → ℤ) :=
  ∃ u k, ∀ {S : Type} {G : Ctx S} {T : S → Trap p}, TrapW p G T →
    IP G u k (fun t => x (T t))

def BitPlan (x : Trap p → Bool) (u : ℕ) :=
  ∀ {S : Type} {G : Ctx S} {T : S → Trap p}, TrapW p G T →
    ∃ H, Plan G H u ∧ Known H (fun t => x (T t))

def BitNet (x : Trap p → Bool) := ∃ u, BitPlan x u

theorem trapStable {S : Type} : Stable (S:=S) (TrapW p) := sv _ (sv _ (sv _ sz))

variable {x y : Trap p → ℤ} {a b : Trap p → Bool}
theorem BitNet.const (a : Bool) : BitNet (p:=p) (fun _ => a) :=
  ⟨0,fun _ => ⟨_,.nil,kc _⟩⟩

theorem BitNet.combine (ha : BitNet a) (hb : BitNet b) (f : Bool → Bool → Bool) :
    BitNet (fun t => f (a t) (b t)) := by
  obtain ⟨u,h⟩ := ha
  obtain ⟨v,l⟩ := hb
  refine ⟨u+v+1,?_⟩
  intro S G T w
  obtain ⟨_,q,m⟩ := h w
  obtain ⟨_,s,n⟩ := l (trapStable q.sub w)
  obtain ⟨_,r,z⟩ := gate (m.up s) n f
  exact ⟨_,(q.seq s).seq r,z⟩

theorem BitNet.all {n : ℕ} {c : Trap p → Fin n → Bool}
    (h : ∀ i, BitNet (fun t => c t i)) : BitNet (fun t => decide (∀ i, c t i = true)) := by
  choose u hu using h
  let v := Finset.univ.sup u
  refine ⟨n*v+n,?_⟩
  intro S G T w
  have a : Calc G (n*v) (Vec n Known) (fun t => c (T t)) := by
    apply Calc.vec (fun _ _ e _ z => z.imp_left (fun h => e h))
    intro i D e
    obtain ⟨_,q,b⟩ := hu i (trapStable e w)
    exact ⟨_,q.weaken (Finset.le_sup (f:=u) (Finset.mem_univ i)),b⟩
  obtain ⟨_,s,b⟩ := a G Set.Subset.rfl
  obtain ⟨_,r,z⟩ := allFlags b
  exact ⟨_,s.seq r,z⟩

theorem IntNet.const (z : ℤ) : IntNet (p:=p) (fun _ => z) :=
  ⟨0,z.natAbs,fun _ => ic _ Nat.lt_two_pow_self⟩

theorem IntNet.coeff (h : FinitePE.Fits p) (a : Fin p.mBar) (b : Fin p.tau) (i : Fin p.n) :
    IntNet (fun t => Source.centered t a b i) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  exact ⟨_,_,fun w => centerI h.qBits (w a b i)⟩

theorem IntNet.add (a : IntNet x) (b : IntNet y) : IntNet (fun t => x t + y t) := by
  obtain ⟨_,_,f⟩ := a
  obtain ⟨_,_,g⟩ := b
  exact ⟨_,_,fun w => iAdd (f w) (g w)⟩

theorem IntNet.mul (a : IntNet x) (b : IntNet y) : IntNet (fun t => x t * y t) := by
  obtain ⟨_,_,f⟩ := a
  obtain ⟨_,_,g⟩ := b
  exact ⟨_,_,fun w => iMul (f w) (g w)⟩

theorem IntNet.neg (a : IntNet x) : IntNet (fun t => -x t) := by
  obtain ⟨_,_,f⟩ := a
  exact ⟨_,_,fun w => negI (f w)⟩

theorem IntNet.lt (a : IntNet x) : BitNet (fun t => decide (x t < 0)) := by
  obtain ⟨u,k,f⟩ := a
  refine ⟨u+k*4,?_⟩
  intro S G T w
  obtain ⟨_,q,v⟩ := f w G Set.Subset.rfl
  obtain ⟨_,s,g⟩ := less v.pos v.neg v.p v.nbound
  refine ⟨_,q.seq s,?_⟩
  convert g using 1
  funext t
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

theorem IntNet.zero (a : IntNet x) : BitNet (fun t => decide (x t = 0)) := by
  have f := a.lt.combine a.neg.lt fun u v => !(u || v)
  convert f using 1
  funext t
  exact Bool.eq_iff_iff.mpr (by simp;omega)

theorem IntNet.mux (c : BitNet a) (h : IntNet x) (l : IntNet y) :
    IntNet (fun t => if a t then x t else y t) := by
  obtain ⟨u,k,f⟩ := h
  obtain ⟨v,m,g⟩ := l
  obtain ⟨r,j⟩ := c
  let n := max k m
  refine ⟨r+u+v+(n*3+n*3),n,?_⟩
  intro S G T w D e
  obtain ⟨_,q,b⟩ := j (trapStable e w)
  obtain ⟨_,s,z⟩ := f w _ (e.trans q.sub)
  obtain ⟨_,d,y⟩ := g w _ ((e.trans q.sub).trans s.sub)
  obtain ⟨_,o,t⟩ := iMux (b.up (s.seq d)) ((sti d.sub z).expand (le_max_left _ m))
    (y.expand (le_max_right k _))
  exact ⟨_,((q.seq s).seq d).seq o,t⟩

end Guard

end
end ExpLUTSaved.KeyNet.Fast
