import PE.ExpLUT.Practical.CircuitUniformSizing
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
variable {P : ℕ → Params} (H : ∀ i, Fits (P i))
theorem Bounded.ap {g : ℕ → A → B} {x : ℕ → A} (h : Bounded g) (a : Bounded x) :
    Bounded (fun i => g i (x i)) :=
  (h.pair a).map (fun z => z.1 z.2)

theorem Bounded.restrict {T : A → Prop} {x : ℕ → A} (h : Bounded x) (a : ∀ i, T (x i)) :
    Bounded (fun i => (⟨x i,a i⟩ : Subtype T)) := by
  apply Set.Finite.of_finite_image (f := Subtype.val) _ (Subtype.val_injective.injOn)
  apply (show (Set.range x).Finite from h).subset
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i,rfl⟩

include H
theorem layouts : Bounded (fun i => norm (P i)) := by
  have b := ExpLUTSaved.dimensions H
  obtain ⟨q,p⟩ := moduli H
  have qn := (q.map List.prod).cost
  have e : PolyCost (fun i => (P i).errorCutoff) 0 := by
    apply qn.mono
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := (H i).alg
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans t.le
  have k : PolyCost (fun i => (P i).keyCutoff) 0 := by
    apply qn.mono
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := (H i).alg
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans t.le
  have c : PolyCost (fun i => (P i).crtBits) 0 := (cn 31).mono (fun i => (H i).limb)
  have a : PolyCost (fun i => (P i).baseBits) 0 := (cn 32).mono (fun i => (H i).alg.2.2.2.1.le)
  have g : PolyCost (fun i => (P i).betaG) 0 := by
    apply (cn (2^32)).mono
    intro i
    rw [(H i).alg.2.2.2.2.1]
    exact Nat.pow_le_pow_right (by decide) (H i).alg.2.2.2.1.le
  have m : PolyCost (fun i => (P i).mc) 0 := by
    apply b.left.mono
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := (H i).alg
    exact t
  have B : PolyCost (fun i => (P i).B) 0 := by
    apply b.W.mono
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r,w,_⟩ := (H i).alg
    rw [w]
    exact Nat.le_self_pow (by omega) _
  let build := fun (n : ℕ) (q p : List ℕ) (c a g t e y w B r W l m u v : ℕ) =>
    Params.mk n q p c a g t e y w 1 B r W l m 1 (2*(v : ℚ)/13) (if u = 0 then 0 else 1) 0 u v
  have first := (finite_of b.n).map build
  have left := (((((first.ap q).ap p).ap (finite_of c)).ap (finite_of a)).ap (finite_of g)).ap (finite_of b.tau)
  have right := ((((left.ap (finite_of b.ell)).ap (finite_of b.alphabet)).ap (finite_of b.w)).ap
      (finite_of B)).ap (finite_of b.r)
  exact ((((right.ap (finite_of b.W)).ap (finite_of b.left)).ap (finite_of m)).ap (finite_of e)).ap
    (finite_of k)

theorem bounded (f : ∀ p, Fits p → ℕ) :
    PolyCost (fun i => f (norm (P i)) (valid (H i))) 0 :=
  (((layouts H).restrict (T := Fits) (fun i => valid (H i))).map (fun x => f x.1 x.2)).cost

end Size
end ExpLUTSaved.Uniform.Portable
