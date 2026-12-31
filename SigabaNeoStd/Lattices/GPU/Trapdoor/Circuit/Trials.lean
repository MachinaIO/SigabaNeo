import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Finite word draws for both blocks of the key

Each residue reuses the shared IR trial network. Its threshold and
first accepted word are checked against the corresponding row of the
little-endian GPU tape. A single exhausted row invalidates the key.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open Cslib PtxSym Hardware SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Fixed.Unsigned (Word U64 Context Flag)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {C : Context} {w n q : ℕ} {r : C.Input} {ι : Type}

abbrev KeyInput (C : Context) (w : ℕ) := Word C (8*(8*Layout.keyWords w))
abbrev LeftIndex := Fin 136 × Fin 1024
abbrev SecretIndex (w : ℕ) := Fin w × Fin 136 × Fin 1024

def leftTrial (a : KeyInput C w) (i : LeftIndex) : Rns.Trial C :=
  Rns.scan 2013265921 (UInt64.ofNat (uniformLimit 64 2013265921)) a.atWord
    ((finProdFinEquiv i).val*5) 5

def secretIndex (w : ℕ) : SecretIndex w ≃ Fin (w*(136*1024)) :=
  ((Equiv.refl (Fin w)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def secretTrial (a : KeyInput C w) (i : SecretIndex w) : Rns.Trial C :=
  Rns.scan 5 (UInt64.ofNat (uniformLimit 64 5)) a.atWord
    (136*1024*5 + (secretIndex w i).val*3) 3

def rawKey (w : ℕ) (v : ByteArray) :=
  Layout.key w (Layout.words (Layout.keyWords w) v)

theorem leftTrial_eq (a : KeyInput C w) (r : C.Input) (i : LeftIndex) :
    (leftTrial a i).eval r = Rns.trialResult (Algo.Rejection.first (2^64) 2013265921 5
      ((rawKey w (tapeBytes (a.bits r).toFin)).1 i)) := by
  rw [leftTrial, Rns.scan_eval _ _ _ _ (tapeBytes (a.bits r).toFin)
    (fun j ↦ (Word.value_atWord a j r).trans (wordAt_tape (a.bits r) j).symm)]
  refine Rns.coeff_first (by decide) (by decide) (by decide) _ _ _ _ ?_
  intro j
  rw [Nat.add_comm _ j.val, Nat.mul_comm (finProdFinEquiv i).val 5]
  rfl

theorem secretTrial_eq (a : KeyInput C w) (r : C.Input) (i : SecretIndex w) :
    (secretTrial a i).eval r = Rns.trialResult (Algo.Rejection.first (2^64) 5 3
      ((rawKey w (tapeBytes (a.bits r).toFin)).2 i)) := by
  rw [secretTrial, Rns.scan_eval _ _ _ _ (tapeBytes (a.bits r).toFin)
    (fun j ↦ (Word.value_atWord a j r).trans (wordAt_tape (a.bits r) j).symm)]
  refine Rns.coeff_first (by decide) (by decide) (by decide) _ _ _ _ ?_
  intro j
  rw [Nat.add_assoc, Nat.add_comm _ j.val, Nat.mul_comm (secretIndex w i).val 3]
  rfl

def allFlags (e : ι ≃ Fin n) (f : ι → Flag C) : Flag C :=
  ((List.finRange n).map e.symm).foldr (fun i a ↦ (f i).and a) (.lit true)

theorem allFlags_eq (e : ι ≃ Fin n) (f : ι → Flag C) (r : C.Input) :
    (allFlags e f).test r = true ↔ ∀ i, (f i).test r = true := by
  have loop (l : List ι) :
      (l.foldr (fun i a ↦ (f i).and a) (Flag.lit true)).test r = true ↔
        ∀ i ∈ l, (f i).test r = true := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  rw [allFlags, loop]
  exact ⟨fun h i ↦ h i (List.mem_map.mpr ⟨e i, List.mem_finRange _, e.symm_apply_apply _⟩),
    fun h i _ ↦ h i⟩

def complete (e : ι ≃ Fin n) (f : ι → Rns.Trial C) : Flag C :=
  allFlags e (fun i ↦ (f i).found)

theorem complete_eq (e : ι ≃ Fin n) {f : ι → Rns.Trial C} {x : ι → Option (Fin q)}
    (hf : ∀ i, (f i).eval r = Rns.trialResult (x i)) :
    (complete e f).test r = true ↔ ∀ i, (x i).isSome := by
  rw [complete, allFlags_eq]
  apply forall_congr'
  intro i
  have hu := congrArg Prod.fst (hf i)
  cases h : x i <;> rw [h] at hu <;> exact iff_of_eq (congrArg (· = true) hu)

theorem trial_value {f : Rns.Trial C} {x : Option (Fin q)}
    (hf : f.eval r = Rns.trialResult x) (hx : x.isSome) :
    f.data.value r = UInt64.ofNat (x.get hx).val := by
  cases x with
  | none => contradiction
  | some z => exact congrArg Prod.snd hf

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
