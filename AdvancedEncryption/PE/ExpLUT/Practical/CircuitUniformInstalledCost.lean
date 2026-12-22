import PE.ExpLUT.Practical.CircuitUniformController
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

theorem Certified.fixed [Finite S] (h : Certified t c e u v E F f)
    (a : A) (y : ℕ → B) (l : PolyCost (fun i => (F (y i)).length) d) :
    let W := data E a
    let M := staged t c e W
    (∀ n, (M n).descLen = (M 0).descLen) ∧
    PolyCost (fun i => (M (F (y i)).length).cost) (d*e) ∧
    Assembler.Budget (fun i => f (a,y i)) (d*v) := by
  let W := data E a
  have m := (((cn W.length).add l).add (cn 1)).weaken (b := d) (by simp)
  have j : PolyCost (fun i => (staged t c e W (F (y i)).length).cost) (d*e) :=
    (((cn 2).mul ((cn c).mul (m.pow e))).add (cn (staged t c e W 0).descLen)).weaken (by simp)
  refine ⟨fun _ => rfl,j,Assembler.poly ?_⟩
  exact (((cn u).mul (m.pow v)).weaken (b := d*v) (by simp)).mono fun i => h.limit a (y i)

end Virtual
end ExpLUTSaved.Uniform
