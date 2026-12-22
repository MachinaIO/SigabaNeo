import PE.ExpLUT.Practical.CircuitUniformRootOrder

/-! Serialize unpadded binary extension parameters into the working
registers. Only the divisor is saturated, using the exact quotient lemma. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
variable {A : Type} {E : A ↪ List Bool}

open Adjustable (Spec cap wireSpec len)
abbrev Triple := ℕ × ℕ × ℕ
abbrev encTriple := encPair encNat (encPair encNat encNat)
def triple (a : Extension.Profile) : Triple := (a.raw,a.step,a.cutoff)
def field (k x : ℕ) := (List.range k).map (fun i => x.testBit i)
def registers (k : ℕ) (x : Triple) :=
  field 130 (min x.1 (2^129)) ++ (field (len k) x.2.1 ++ field (len k) x.2.2)

theorem field_pt {x : A → ℕ} (k : ℕ) (h : ComputableTidilyInPolyTime x E encNat) :
    ComputableTidilyInPolyTime (fun a => field k (x a)) E encBits :=
  mapBits (f := fun a i => (x a).testBit i) (const k) (binary_testBit (h.comp (fst _ _)) (snd _ _))

theorem registers_pt (k : ℕ) :
    ComputableTidilyInPolyTime (registers k) encTriple encBits := by
  have f : ComputableTidilyInPolyTime (fun x : Triple => x.1) encTriple encNat := by fun_prop
  have m : ComputableTidilyInPolyTime (fun x : Triple => min x.1 (2^129)) encTriple encNat := by
    simp only [min_def]
    exact ite_decide (binary_le' f (const _)) f (const _)
  exact bitsAppend (field_pt _ m)
    (bitsAppend (field_pt _ (by fun_prop)) (field_pt _ (by fun_prop)))

private theorem split {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y i) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  change List.ofFn (fun i => Fin.addCases (motive := fun _ => Bool) x y (Fin.castAdd n i)) ++ _ = _
  simp only [Fin.addCases_left,Fin.addCases_right]

private theorem list_eq (k x : ℕ) :
    field k x = List.ofFn (fun i : Fin k => x.testBit i.val) := by
  apply List.ext_getElem
  · simp [field]
  intro i h l
  simp only [field,List.getElem_map,List.getElem_range,List.getElem_ofFn]

theorem registers_eq {k : ℕ} (s : Spec k) :
    registers k (triple s.a) = Param.bits wireSpec s := by
  change _ = List.ofFn (fun i => Fin.addCases (m := 130) (motive := fun _ => Bool)
    (fun j => (cap s.a).testBit j.val)
    (Fin.addCases (m := len k) (n := len k) (fun j => s.a.step.testBit j.val)
      (fun j => s.a.cutoff.testBit j.val)) i)
  rw [split]
  unfold registers triple
  dsimp only
  rw [list_eq,list_eq,list_eq]
  exact congrArg (List.ofFn (fun i : Fin 130 => (cap s.a).testBit i.val) ++ ·)
    (split (fun i : Fin (len k) => s.a.step.testBit i.val)
      (fun i : Fin (len k) => s.a.cutoff.testBit i.val)).symm

end ExpLUTSaved.Uniform.Binary
