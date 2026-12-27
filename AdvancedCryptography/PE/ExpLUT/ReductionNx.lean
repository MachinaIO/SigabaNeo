import PE.ExpLUT.ReductionSetup

/-!
# The bound on instance words

`Consts.Nx` bounds the length of every instance word (`enc_length_le`): the word is the registry's
encoding of a Module-LWE pair of rank `1` (`encodeSample`), a framed matrix of `R N` rows of `N`
framed residues followed by `R N` framed residues, and a residue mod `q` has at most `Nat.size q`
bits. With R6's `setupGoal_of` this gives `SetupGoal` (`setupGoal`).
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo Turing.MultiTapeTM

/-- A list of framed words, each at most `K` long. -/
theorem length_flatMap_frame_le {α : Type} (f : α → List Bool) (K : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ K) →
      (l.flatMap (frame ∘ f)).length ≤ l.length * (2 * K + 1)
  | [], _ => by simp
  | x :: l, h => by
    have ih := length_flatMap_frame_le f K l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, Function.comp_apply, length_frame,
      List.length_cons]
    nlinarith

theorem length_encList_le {α : Type} (e : α ↪ List Bool) (K : ℕ) (l : List α)
    (h : ∀ x ∈ l, (e x).length ≤ K) : (encList e l).length ≤ l.length * (2 * K + 1) :=
  length_flatMap_frame_le (fun x => e x) K l h

theorem bits_length_le {q : ℕ} [NeZero q] (x : ZMod q) : (Nat.bits x.val).length ≤ Nat.size q := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt (ZMod.val_lt x))

/-- The encoding of a Module-LWE pair of rank `1`, with `r` rows of `n` residues mod `q`. -/
theorem encodeSample_length_le {r n q : ℕ} [NeZero q]
    (pair : Matrix (Fin r) (Fin 1) (Fin n → ZMod q) × (Fin r → Fin n → ZMod q)) :
    (Cslib.Crypto.ModuleLWE.encodeSample pair).length ≤
      2 * (r * n * (2 * (1 * n * (2 * Nat.size q + 1)) + 1)) + 1 + r * n * (2 * Nat.size q + 1) := by
  set B := Nat.size q
  have hrow : ∀ row ∈ List.ofFn (fun i : Fin (r * n) => List.ofFn fun j : Fin (1 * n) =>
      (Cslib.Crypto.expandModuleMatrix pair.1 i j).val),
      (encList encNat row).length ≤ 1 * n * (2 * B + 1) := by
    intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    refine le_trans (length_encList_le encNat B _ fun x hx => ?_) (by rw [List.length_ofFn])
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact bits_length_le _
  have hM := length_encList_le (encList encNat) (1 * n * (2 * B + 1)) _ hrow
  have hb := length_encList_le encNat B
    (List.ofFn fun c : Fin (r * n) => (Cslib.Crypto.flattenPolyVec pair.2 c).val)
    fun x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact bits_length_le _
  rw [List.length_ofFn] at hM hb
  have hE : Cslib.Crypto.ModuleSIS.encodeMatrix pair.1 = encList (encList encNat)
      (List.ofFn fun i : Fin (r * n) => List.ofFn fun j : Fin (1 * n) =>
        (Cslib.Crypto.expandModuleMatrix pair.1 i j).val) := rfl
  show (frame (Cslib.Crypto.ModuleSIS.encodeMatrix pair.1) ++ encList encNat
    (List.ofFn fun c : Fin (r * n) => (Cslib.Crypto.flattenPolyVec pair.2 c).val)).length ≤ _
  rw [hE]
  rw [List.length_append, length_frame]
  omega

/-- **Every instance word fits `Nx` bits.** -/
theorem enc_length_le (C : Consts) (inst : Bridge.CInst C.D) :
    (Bridge.enc C.D inst).length ≤ C.Nx := by
  have : NeZero C.D.q := ⟨by have := C.D.one_lt_q; omega⟩
  exact encodeSample_length_le _

/-- **Part 2, the setup.** -/
theorem setupGoal : SetupGoal := setupGoal_of enc_length_le

end AdvancedCryptography.ExpLUT.Red

end
