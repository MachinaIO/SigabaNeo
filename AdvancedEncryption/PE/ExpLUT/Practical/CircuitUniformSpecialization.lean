import PE.ExpLUT.Practical.CircuitUniformPrefixCost

/-! Specialization with the complete transition table charged. The
clock polynomial is shared across all architectures. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
  {f : A × B → List Bool} {t : MultiTapeTM k Bool S}
  {c e u v : ℕ}
local notation "cn" => PolyCost.const

def data (E : A ↪ List Bool) (a : A) := MultiTapeTM.frame (E a)

def clock (c e m n : ℕ) := c*(m+n+1)^e
noncomputable def staged [Finite S] (t : MultiTapeTM k Bool S) (c e : ℕ) (p : List Bool) (n : ℕ) :=
  machine p t (clock c e p.length n)

structure Certified [Finite S] (t : MultiTapeTM k Bool S) (c e u v : ℕ)
    (E : A ↪ List Bool) (F : B ↪ List Bool) (f : A × B → List Bool) : Prop where
  exact_run : ∀ (a : A) (b : B) n, (F b).length ≤ n →
    (staged t c e (data E a) n).run (F b) = PMF.pure (f (a,b))
  limit : ∀ a b, (f (a,b)).length ≤ u*((data E a).length+(F b).length+1)^v

theorem specialize (h : Pipeline (encPair E F) f) :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (t : MultiTapeTM k Bool S) (c e u v : ℕ),
      Certified t c e u v E F f := by
  obtain ⟨k,S,hS,t,c,e,u,v,_,_,_,run,bound,_⟩ := h
  refine ⟨k,S,hS,t,c,e,u,v,?_⟩
  constructor
  · intro a b n l
    rw [staged,law]
    apply run (a,b) ((data E a).length+n)
    change (data E a ++ F b).length ≤ _
    rw [List.length_append]
    omega
  · intro a b
    have q := bound (a,b)
    change (f (a,b)).length ≤ u*((data E a ++ F b).length+1)^v at q
    rwa [List.length_append] at q

structure Charges (M : ℕ → Machine) (d e : ℕ) : Prop where
  deterministic : ∀ i, (M i).Deterministic
  states : PolyCost (fun i => (M i).states) d
  description : PolyCost (fun i => (M i).descLen) (2*d)
  time : PolyCost (fun i => (M i).time) (d*e)
  cost : PolyCost (fun i => (M i).cost) (max (d*e) (2*d))

theorem charges [Finite S] (tm : MultiTapeTM k Bool S) (c e : ℕ)
    {P : ℕ → List Bool} {N : ℕ → ℕ} (a : PolyCost (fun i => (P i).length) d)
    (b : PolyCost N d) :
    Charges (fun i => staged tm c e (P i) (N i)) d e := by
  have l := ((a.add b).add (cn 1)).weaken (b := d) (by simp)
  have z : PolyCost (fun i => clock c e (P i).length (N i)) (d*e) :=
    ((cn c).mul (l.pow e)).weaken (by simp)
  exact ⟨fun _ => Machine.deterministic_ofTM _ _,stateBound tm a,descBound tm a,
    ((cn 2).mul z).weaken (by simp),costBound tm a z⟩

theorem Certified.family [Finite S] (h : Certified t c e u v E F f)
    {X : ℕ → A × B} (w : PolyCost (fun i => (encPair E F (X i)).length) d) :
    let M := fun i => staged t c e (data E (X i).1) (F (X i).2).length
    Charges M d e ∧ Assembler.Budget (fun i => f (X i)) (d*v) := by
  have a : PolyCost (fun i => (data E (X i).1).length) d := by
    apply w.mono
    intro i
    rw [encPair_apply,List.length_append]
    exact Nat.le_add_right _ _
  have b := w.mono (fun i => length_le_encPair_right E F (X i))
  have r := ((w.add (cn 1)).weaken (b := d) (by simp)).pow v
  refine ⟨charges _ _ _ a b,Assembler.poly ?_⟩
  apply (((cn u).mul r).weaken (b := d*v) (by simp)).mono
  intro i
  rw [encPair_apply,List.length_append]
  exact h.limit _ _

end Virtual
end ExpLUTSaved.Uniform
