import PE.ExpLUT.Spec
import PE.ExpLUT.RunBits
import SigabaNeoStd.Lattices.RingLWEInst

/-!
# Laws of lists of samples

* `Enum ι`: a complete list of `ι` without duplicates; `Enum.fin`, `Enum.prod`, `Enum.sum`;
* `pi_map_list`: independent coordinates over `ι`, listed in the order of an enumeration, are
  independent coordinates over `Fin n`, listed in order; `pi_pi_map_list`: the same for a family
  of rows (`flatMap`);
* `ofFn_eq_range`, `block_block`: lists of samples;
* `sampleCoefs_unif`: the elements `SampleU` writes are the coefficients of `unifRing` ring
  elements; `coins_unifRings`: their law.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open Cslib Cslib.Probability Dim SigabaNeo.Lattices

/-- A complete list without duplicates. -/
structure Enum (ι : Type) [DecidableEq ι] where
  l : List ι
  nodup : l.Nodup
  complete : ∀ x, x ∈ l

/-- `Fin n` in order. -/
def Enum.fin (n : ℕ) : Enum (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

/-- Pairs, the first coordinate slowest. -/
def Enum.prod {α β : Type} [DecidableEq α] [DecidableEq β] (Ea : Enum α) (Eb : Enum β) : Enum (α × β) :=
  ⟨Ea.l ×ˢ Eb.l, Ea.nodup.product Eb.nodup, fun x => List.mem_product.mpr ⟨Ea.complete _, Eb.complete _⟩⟩

/-- A sum: the left summand first. -/
def Enum.sum {α β : Type} [DecidableEq α] [DecidableEq β] (Ea : Enum α) (Eb : Enum β) : Enum (α ⊕ β) :=
  ⟨Ea.l.map Sum.inl ++ Eb.l.map Sum.inr,
    List.Nodup.append (Ea.nodup.map Sum.inl_injective) (Eb.nodup.map Sum.inr_injective)
      (by simp [List.disjoint_left]),
    fun x => by rcases x with a | b <;> simp [Ea.complete, Eb.complete]⟩

theorem ofFn_comp_get {ι α : Type} (l : List ι) (v : ι → α) :
    List.ofFn (fun k : Fin l.length => v (l.get k)) = l.map v := by
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

/-- **Independent coordinates, listed in the order of an enumeration.** -/
theorem pi_map_list {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α] (U : PMF α) (E : Enum ι) :
    (PMF.pi fun _ : ι => U).map (fun v => E.l.map v) =
      (PMF.pi fun _ : Fin E.l.length => U).map List.ofFn := by
  let e : Fin E.l.length ≃ ι := E.nodup.getEquivOfForallMemList E.l E.complete
  rw [← pi_comp_equiv U e, PMF.map_comp]
  congr 1
  funext v
  simp only [Function.comp_apply]
  rw [← ofFn_comp_get]
  rfl

theorem flatMap_product {α β γ : Type} (la : List α) (lb : List β) (h : α → β → γ) :
    la.flatMap (fun a => lb.map (h a)) = (la ×ˢ lb).map fun p => h p.1 p.2 := by
  induction la with
  | nil => rfl
  | cons a la ih =>
    simp only [List.flatMap_cons, ih, List.product_cons, List.map_append, List.map_map]
    rfl

/-- **Independent rows of independent coordinates, listed row after row.** -/
theorem pi_pi_map_list {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Finite γ] (U : PMF γ)
    (Ea : Enum α) (Eb : Enum β) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => U).map
        (fun h => Ea.l.flatMap fun a => Eb.l.map (h a)) =
      (PMF.pi fun _ : α × β => U).map (fun v => (Ea.prod Eb).l.map v) := by
  rw [← pi_curry, PMF.map_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, flatMap_product]
  rfl

theorem ofFn_eq_range {α : Type} (n : ℕ) (g : ℕ → α) :
    List.ofFn (fun j : Fin n => g j) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem block_block (k n : ℕ) (cs : List Bool) (r j : ℕ) (hj : j < n) :
    Samplers.block k (Samplers.block (n * k) cs r) j = Samplers.block k cs (r * n + j) := by
  unfold Samplers.block
  congr 1
  funext i
  simp only [Samplers.bit, List.getD_eq_getElem?_getD]
  have hlt : k * j + i < n * k := by
    have := i.isLt
    calc k * j + i < k * j + k := by omega
      _ = k * (j + 1) := by ring
      _ ≤ k * n := Nat.mul_le_mul_left _ hj
      _ = n * k := Nat.mul_comm _ _
  rw [List.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some, List.getD_eq_getElem?_getD]
  congr 2
  ring

variable (D : Dims)

/-- **The elements `SampleU` writes**: the coefficients of `n` ring elements `unifRing`. -/
theorem sampleCoefs_unif (n : ℕ) (cs : List Bool) :
    sampleCoefs D.N D.K n D.K (uCoef D.K) cs =
      ((List.range n).map fun r => Samplers.unifRing D (Samplers.block (D.N * D.K) cs r)).flatMap
        (coefsOf D) := by
  induction n with
  | zero => simp [sampleCoefs]
  | succ n ih =>
    simp only [sampleCoefs] at ih ⊢
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.map_append,
      List.flatMap_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map]
    rw [coefsOf, rcoefs, ← ofFn_eq_range]
    congr 1
    funext j
    simp only [Function.comp_apply, Samplers.unifRing, Samplers.ringOf,
      Negacyclic.coeffs_ofCoeffs, Samplers.unifCoef, uCoef]
    rw [block_block D.K D.N cs n j j.isLt, Nat.mul_comm n D.N]

/-- **The law of `n` ring elements `unifRing`**, from `n N K` coins. -/
theorem coins_unifRings (n : ℕ) :
    (Samplers.coins (n * (D.N * D.K))).map
        (fun cs => (List.range n).map fun r => Samplers.unifRing D (Samplers.block (D.N * D.K) cs r)) =
      (PMF.pi fun _ : Fin n => Samplers.unifRingLaw D).map List.ofFn := by
  have h := Samplers.coins_map_blocks n (D.N * D.K) (Samplers.unifRing D)
  rw [show (Samplers.coins (D.N * D.K)).map (Samplers.unifRing D) = Samplers.unifRingLaw D from rfl]
    at h
  rw [← h, PMF.map_comp]
  congr 1
  funext cs
  simp only [Function.comp_apply]
  exact (ofFn_eq_range n _).symm

/-! ### Lists of independent draws -/

section Lists

/-- `n` independent draws of `U`, listed in order. -/
noncomputable def lawL {α : Type} [Finite α] (U : PMF α) (n : ℕ) : PMF (List α) :=
  (PMF.pi fun _ : Fin n => U).map List.ofFn

/-- Independent coordinates listed along an enumeration of length `n`. -/
theorem lawL_enum {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α] (U : PMF α) (E : Enum ι)
    {n : ℕ} (hn : E.l.length = n) (f : (ι → α) → List α) (hf : ∀ v, f v = E.l.map v) :
    (PMF.pi fun _ : ι => U).map f = lawL U n := by
  subst hn
  rw [show f = fun v => E.l.map v from funext hf, pi_map_list]
  rfl

/-- One draw, as a list. -/
theorem lawL_one {α : Type} [Finite α] (U : PMF α) : U.map (fun a => [a]) = lawL U 1 := by
  conv_lhs => rw [← PMF.pi_map_eval (fun _ : Fin 1 => U) 0]
  rw [PMF.map_comp]
  rfl

/-- A family of rows is a family over pairs. -/
theorem map_pi_pi {α β γ δ : Type} [Fintype α] [Fintype β] [Finite γ] (U : PMF γ)
    (f : (α → β → γ) → δ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => U).map f =
      (PMF.pi fun _ : α × β => U).map (fun v => f fun a b => v (a, b)) := by
  rw [← pi_curry, PMF.map_comp]
  rfl

/-- A family of matrices is a family over triples. -/
theorem map_pi_pi_pi {α β γ ε δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Finite ε]
    (U : PMF ε) (f : (α → β → γ → ε) → δ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => PMF.pi fun _ : γ => U).map f =
      (PMF.pi fun _ : α × (β × γ) => U).map (fun v => f fun a b c => v (a, (b, c))) := by
  rw [← pi_curry (ι := β) (κ := γ), PMF.pi_map, ← pi_curry (ι := α) (κ := β × γ), PMF.map_comp,
    PMF.map_comp]
  rfl

/-- **Seven independent blocks.** Mapping each block before the continuation. -/
theorem chain7 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ β₁ β₂ β₃ β₄ β₅ β₆ β₇ γ : Type}
    {p₁ : PMF α₁} {p₂ : PMF α₂} {p₃ : PMF α₃} {p₄ : PMF α₄} {p₅ : PMF α₅} {p₆ : PMF α₆}
    {p₇ : PMF α₇} {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {f₃ : α₃ → β₃} {f₄ : α₄ → β₄} {f₅ : α₅ → β₅}
    {f₆ : α₆ → β₆} {f₇ : α₇ → β₇} {q₁ : PMF β₁} {q₂ : PMF β₂} {q₃ : PMF β₃} {q₄ : PMF β₄}
    {q₅ : PMF β₅} {q₆ : PMF β₆} {q₇ : PMF β₇}
    (h₁ : p₁.map f₁ = q₁) (h₂ : p₂.map f₂ = q₂) (h₃ : p₃.map f₃ = q₃) (h₄ : p₄.map f₄ = q₄)
    (h₅ : p₅.map f₅ = q₅) (h₆ : p₆.map f₆ = q₆) (h₇ : p₇.map f₇ = q₇)
    (G : β₁ → β₂ → β₃ → β₄ → β₅ → β₆ → β₇ → γ) :
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
      p₅.bind fun a₅ => p₆.bind fun a₆ => p₇.map fun a₇ =>
        G (f₁ a₁) (f₂ a₂) (f₃ a₃) (f₄ a₄) (f₅ a₅) (f₆ a₆) (f₇ a₇)) =
    (q₁.bind fun b₁ => q₂.bind fun b₂ => q₃.bind fun b₃ => q₄.bind fun b₄ =>
      q₅.bind fun b₅ => q₆.bind fun b₆ => q₇.map fun b₇ => G b₁ b₂ b₃ b₄ b₅ b₆ b₇) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

end Lists

/-! ### Enumerations of the index types of a ciphertext -/

/-- An enumeration carried along an injective, surjective map. -/
def Enum.map {α β : Type} [DecidableEq α] [DecidableEq β] (E : Enum α) (e : α → β)
    (inj : Function.Injective e) (surj : Function.Surjective e) : Enum β :=
  ⟨E.l.map e, E.nodup.map inj, fun y => by
    obtain ⟨x, rfl⟩ := surj y
    exact List.mem_map_of_mem (E.complete x)⟩

theorem product_eq_flatMap {α β : Type} (la : List α) (lb : List β) :
    la ×ˢ lb = la.flatMap fun a => lb.map fun b => (a, b) := by
  rw [flatMap_product]
  simp

@[simp] theorem length_sprod {α β : Type} (la : List α) (lb : List β) :
    (la ×ˢ lb).length = la.length * lb.length :=
  List.length_product la lb

theorem cols_eq (τ : ℕ) : cols τ = fins 2 ×ˢ fins τ := by
  rw [cols, flatMap_product]
  simp

theorem jhs_eq : jhs D = fins D.b ×ˢ fins 2 := by
  rw [jhs, flatMap_product]
  simp

/-- The gadget columns. -/
def enumCols (τ : ℕ) : Enum (Col τ) :=
  ⟨cols τ, by rw [cols_eq]; exact ((Enum.fin 2).prod (Enum.fin τ)).nodup,
    fun x => by rw [cols_eq]; exact ((Enum.fin 2).prod (Enum.fin τ)).complete x⟩

/-- The columns of `B`. -/
noncomputable def enumBcols : Enum (BCol (Wb D) (setting D).τ) :=
  ⟨bcols D, ((Enum.fin D.mb).sum (Enum.fin (setting D).τ)).nodup,
    ((Enum.fin D.mb).sum (Enum.fin (setting D).τ)).complete⟩

/-- The helpers. -/
def enumJhs : Enum (Jh D) :=
  ⟨jhs D, by rw [jhs_eq]; exact ((Enum.fin D.b).prod (Enum.fin 2)).nodup,
    fun x => by rw [jhs_eq]; exact ((Enum.fin D.b).prod (Enum.fin 2)).complete x⟩

/-- The digit indices `(r, j, i)`, in the order of `cdL`: `j` slowest, then `(r, i)`. -/
def enumDig (τ : ℕ) : Enum (Dig τ) :=
  ((enumCols τ).prod (enumCols τ)).map (fun p => (p.2.1, p.1, p.2.2))
    (by rintro ⟨j, r, i⟩ ⟨j', r', i'⟩ h; simp_all)
    (by rintro ⟨r, j, i⟩; exact ⟨(j, r, i), rfl⟩)

theorem cdL_eq (cd : Dig (setting D).τ → Col (setting D).τ → Rg D) :
    cdL cd = ((enumDig (setting D).τ).l ×ˢ cols (setting D).τ).map fun p => cd p.1 p.2 := by
  rw [← flatMap_product]
  simp only [cdL, enumDig, Enum.map, Enum.prod, enumCols]
  rw [List.flatMap_map, product_eq_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_map]

end AdvancedCryptography.ExpLUT.Arch
