import PE.ExpLUT.Practical.CircuitUniformPortableReplay

/-! Explicit bounds on the public block encoding. Source/destination
addresses and all list frames are charged. -/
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
def Short (E : A ↪ List Bool) (x : ℕ → A) (d : ℕ) :=
  PolyCost (fun i => (E (x i)).length) d

theorem unary (h : PolyCost m d) : Short encUnary m d := by
  simpa only [Short,encUnary_apply,List.length_replicate] using h

theorem tape {w : ℕ → List Bool} (h : PolyCost (fun i => (w i).length) d) :
    Short encBits w d := by
  simpa only [Short,encBits_apply] using h

theorem pair {x : ℕ → A} {y : ℕ → B} (h : Short E x d) (g : Short F y d) :
    Short (encPair E F) (fun i => (x i,y i)) d := by
  unfold Short at *
  simp only [length_encPair]
  exact ((((cn 2).mul h).add (cn 1)).add g).weaken (by simp)

theorem Short.raise {x : ℕ → A} (h : Short E x d) (l : d ≤ e) : Short E x e :=
  PolyCost.weaken h l

theorem list_len (xs : List A) (g : A → ℕ) (r : ℕ) (h : ∀ x ∈ xs, g x ≤ r) :
    (xs.map g).sum ≤ xs.length*r := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun x w => h x (List.mem_cons_of_mem _ w))) (h _ (by simp))

theorem ops {xs : ℕ → List Bin} (p : PolyCost n d) (q : PolyCost r d)
    (l : ∀ i, (xs i).length ≤ n i) (h : ∀ i, ∀ x ∈ xs i, x.top ≤ r i) :
    Short encOps xs (2*d) := by
  apply (p.mul (((cn 10).mul q).add (cn 23))).weaken (b := 2*d) (by simp; omega) |>.mono
  intro i
  rw [encOps,length_encList]
  refine (list_len _ _ (10*r i+23) ?_).trans (Nat.mul_le_mul_right _ (l i))
  intro x hx
  have a := h i x hx
  unfold Bin.top at a
  change 2*((encPair encUnary (encPair encUnary (encPair encTruth encUnary)))
    (x.a,x.b,x.fn,x.dst)).length+1 ≤ _
  simp only [length_encPair,encUnary_apply,List.length_replicate,
    show (encTruth x.fn).length = 4 from rfl]
  omega

theorem ref {x : ℕ → Ref} (q : PolyCost r d) (h : ∀ i, (x i).addr ≤ r i) :
    Short encRef x d := by
  apply (((cn 2).mul q).add (cn 3)).weaken (b := d) (by simp) |>.mono
  intro i
  change ((encPair encUnary encLiteral) ((x i).addr,(x i).lit)).length ≤ _
  simp only [length_encPair,encUnary_apply,List.length_replicate,
    show (encLiteral (x i).lit).length = 2 by cases (x i).lit <;> rfl]
  have := h i
  omega

theorem refs {xs : ℕ → List Ref} (p : PolyCost n d) (q : PolyCost r d)
    (l : ∀ i, (xs i).length ≤ n i) (h : ∀ i, ∀ x ∈ xs i, x.addr ≤ r i) :
    Short encRefs xs (2*d) := by
  apply (p.mul (((cn 4).mul q).add (cn 7))).weaken (b := 2*d) (by simp; omega) |>.mono
  intro i
  rw [encRefs,length_encList]
  refine (list_len _ _ (4*r i+7) ?_).trans (Nat.mul_le_mul_right _ (l i))
  intro x hx
  have := h i x hx
  change 2*((encPair encUnary encLiteral) (x.addr,x.lit)).length+1 ≤ _
  simp only [length_encPair,encUnary_apply,List.length_replicate,
    show (encLiteral x.lit).length = 2 by cases x.lit <;> rfl]
  omega

structure Limits (k : Kernel) (n r v : ℕ) : Prop where
  count : k.ops.length ≤ n
  addresses : ∀ x ∈ k.ops, x.top ≤ r
  flag : k.flag.addr ≤ r
  outputs : k.out.length ≤ v
  values : ∀ x ∈ k.out, x.addr ≤ r

theorem kernel {x : ℕ → Kernel} (p : PolyCost n d) (q : PolyCost r d) (y : PolyCost v d)
    (h : ∀ i, Limits (x i) (n i) (r i) (v i)) : Short encKernel x (2*d) :=
  pair (ops p q (fun i => (h i).count) (fun i => (h i).addresses))
    (pair ((ref q (fun i => (h i).flag)).raise (by omega)) (refs y q (fun i => (h i).outputs)
      (fun i => (h i).values)))

end Size
end ExpLUTSaved.Uniform.Portable
