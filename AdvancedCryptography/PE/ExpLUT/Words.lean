import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.Circuit
import PE.ExpLUT.Predicate

/-!
# The words of the ExpLUT circuit

The bit layouts of the master public key, the master secret key, ciphertexts and secret keys of
the circuit `PE.ExpLUT.Circuit`, at dimensions `D : Dims` (in the circuit, `D = dims S κ`). Every word is
a list of ring elements (`mpkList`, `mskList`, `ctList`, `keyList`), each ring element `N`
canonical coefficients of `K` bits, big-endian (`ringsWord`), exactly as the circuit's buffers of
ring elements are unpacked (`Unpack`) and framed.

The orders of the elements (`r` a row, `(r, i) ∈ Col` the gadget column `r K + i`, `a` a row of a
matrix):

* `mpkList`: `B` (row-major over `Fin 2 × BCol`, `BCol = Wb ⊕ Fin K`), `H_k` for `k = (t, s)` in
  the order `2t + s`, `a_t`, `A₀`, `A^in_t`, `A^aut_t` (the tensors `adL`: `(a, j, r, i, c)` ↦
  `A_{(r, j, i)}[a, c]`), `d₀`, `d₁`;
* `mskList`: `mpkList`, then `T` row-major;
* `ctList`: `b`, `h_k`, `c^aut_t` (the tensors `cdL`: `(j, r, i, c)` ↦ `c_{(r, j, i)}[c]`),
  `cinBot_t`, `c^in_t`, `c₀`, `c_m`;
* `keyList`: for each `i < W` the columns `(i, c)`, `c ∈ BCol`; then `(i, k, c)` for `i < W`,
  `k ∈ J`, `c ∈ Col`; then the last `2K` columns. A secret key word is `skWord mpk k`: the public
  key, then the key.

Decoding facts: `relem_coefsOf` (a ring element read back from its coefficients) and
`relems_flatMap` (ring element `r` of a list of ring elements); lengths: `length_mpkList` etc.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit Dim Cslib Matrix

variable (D : Dims)

noncomputable section

/-! ### Ring elements -/

/-- The canonical coefficients of a ring element. -/
def coefsOf (a : Rg D) : List ℕ := rcoefs D.N D.K a

/-- The word of a list of ring elements. -/
def ringsWord (xs : List (Rg D)) : List Bool := unchunk D.K (xs.flatMap (coefsOf D))

@[simp] theorem length_coefsOf (a : Rg D) : (coefsOf D a).length = D.N :=
  length_rcoefs _ _ _

theorem coefsOf_lt (a : Rg D) : ∀ x ∈ coefsOf D a, x < 2 ^ D.K :=
  rcoefs_lt _ _ _

theorem length_flatMap_coefsOf (l : List (Rg D)) :
    (l.flatMap (coefsOf D)).length = l.length * D.N :=
  SigabaNeo.Encode.length_flatMap_uniform _ (length_coefsOf D)

theorem lt_flatMap_coefsOf (l : List (Rg D)) : ∀ y ∈ l.flatMap (coefsOf D), y < 2 ^ D.K := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact coefsOf_lt _ _ _ hx

theorem getD_coefsOf (a : Rg D) (i : Fin D.N) : (coefsOf D a).getD i 0 = (a.coeffs i).val := by
  have hq : (a.coeffs i).val < 2 ^ D.K := (ZMod.val_lt _).trans_le (Nat.sub_le _ _)
  simp [coefsOf, rcoefs, List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hq]

/-- A ring element read back from its canonical coefficients. -/
theorem relem_coefsOf (a : Rg D) : relem D.N D.K (coefsOf D a) = a :=
  relem_rcoefs D.K_pos a

/-- **Ring element `r` of a list of ring elements.** -/
theorem relems_flatMap (xs : List (Rg D)) (r : ℕ) :
    relems D.N D.K (xs.flatMap (coefsOf D)) r = xs.getD r 0 := by
  induction xs generalizing r with
  | nil => simp [relems, relem_nil]
  | cons a xs ih =>
    cases r with
    | zero =>
      simp only [relems, Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getD_cons_zero]
      rw [relem_append _ _ (by simp), relem_coefsOf]
    | succ r =>
      simp only [relems, List.flatMap_cons, List.getD_cons_succ] at ih ⊢
      rw [show (r + 1) * D.N = (coefsOf D a).length + r * D.N by simp; ring,
        List.drop_append, List.drop_of_length_le (by simp), List.nil_append, Nat.add_sub_cancel_left]
      exact ih r

/-- The output of `n` ring elements is the coefficients of the list. -/
theorem rlist_eq (n : ℕ) (f : ℕ → Rg D) :
    rlist D.N D.K n f = ((List.range n).map f).flatMap (coefsOf D) := by
  simp [rlist, coefsOf, List.flatMap_map]

theorem flatMap_rlist (l : List (Rg D)) :
    l.flatMap (coefsOf D) = rlist D.N D.K l.length (fun r => l.getD r 0) := by
  exact (rlist_of_getD D.N D.K (l := l) (f := fun r => l.getD r 0) rfl (fun _ _ => rfl)).symm

/-! ### Enumerations -/

/-- `Fin n` in order. -/
abbrev fins (n : ℕ) : List (Fin n) := List.finRange n

/-- The gadget columns `(r, i)`, in the order `r K + i`. -/
def cols (τ : ℕ) : List (Col τ) := (fins 2).flatMap fun r => (fins τ).map fun i => (r, i)

/-- The columns of `B`: those of `Ā`, then the gadget columns. -/
def bcolsOf (m τ : ℕ) : List (BCol (Fin m) τ) := (fins m).map Sum.inl ++ (fins τ).map Sum.inr

/-- The columns of `B` at `D`. -/
abbrev bcols : List (BCol (Wb D) (setting D).τ) := bcolsOf D.mb (setting D).τ

/-- The helpers `(t, s)`, in the order `2t + s`. -/
def jhs : List (Jh D) := (fins D.b).flatMap fun t => (fins 2).map fun s => (t, s)

variable {D}

/-- A row over the gadget columns. -/
def rowL (v : Col (setting D).τ → Rg D) : List (Rg D) := (cols (setting D).τ).map v

/-- A `2 × 2K` matrix, row-major. -/
def matL (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : List (Rg D) :=
  (fins 2).flatMap fun a => rowL (A a)

/-- A family of digit matrices as the tensor `(a, j, r, i, c)`. -/
def adL (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : List (Rg D) :=
  (fins 2).flatMap fun a => (cols (setting D).τ).flatMap fun j =>
    (cols (setting D).τ).flatMap fun ri => (cols (setting D).τ).map fun c => Ad (ri.1, j, ri.2) a c

/-- A family of digit encodings as the tensor `(j, r, i, c)`. -/
def cdL (cd : Dig (setting D).τ → Col (setting D).τ → Rg D) : List (Rg D) :=
  (cols (setting D).τ).flatMap fun j =>
    (cols (setting D).τ).flatMap fun ri => (cols (setting D).τ).map fun c => cd (ri.1, j, ri.2) c

/-! ### The words -/

/-- The ring elements of the master public key. -/
def mpkList {κ : ℕ} (m : MPKt D κ) : List (Rg D) :=
  (fins 2).flatMap (fun a => (bcols D).map (m.B a)) ++ (jhs D).flatMap (fun k => matL (m.H k)) ++
    (fins κ).flatMap (fun t => rowL (m.a t)) ++ matL m.A0 ++ (fins κ).flatMap (fun t => adL (m.Ain t)) ++
    (fins D.b).flatMap (fun t => adL (m.Aaut t)) ++ [m.d 0, m.d 1]

/-- The ring elements of the master secret key: the public key, then `T`. -/
def mskList {κ : ℕ} (s : MSKt D κ) : List (Rg D) :=
  mpkList s.mpk ++ (fins D.mb).flatMap fun w => (fins (setting D).τ).map fun c => s.T w c

/-- The ring elements of a ciphertext. -/
def ctList {κ : ℕ} (c : CTt D κ) : List (Rg D) :=
  (bcols D).map c.b ++ (jhs D).flatMap (fun k => rowL (c.h k)) ++
    (fins D.b).flatMap (fun t => cdL (c.caut t)) ++ (fins κ).flatMap (fun t => rowL (c.cinBot t)) ++
    (fins κ).flatMap (fun t => cdL (c.cin t)) ++ rowL c.c0 ++ [c.cm]

/-- The ring elements of a key `k_F`, in the order of its columns. -/
def keyList (k : Keyt D) : List (Rg D) :=
  (fins (2 ^ D.b)).flatMap (fun i => (bcolsOf D.mb D.K).map fun c => k (.inl (i, c))) ++
    (fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
      (cols D.K).map fun c => k (.inr (.inl (i, j, c)))) ++
    (cols D.K).map fun c => k (.inr (.inr c))

variable (D)

/-- The word of a master public key. -/
def mpkWord {κ : ℕ} (m : MPKt D κ) : List Bool := ringsWord D (mpkList m)

/-- The word of a master secret key. -/
def mskWord {κ : ℕ} (s : MSKt D κ) : List Bool := ringsWord D (mskList s)

/-- The word of a ciphertext. -/
def ctWord {κ : ℕ} (c : CTt D κ) : List Bool := ringsWord D (ctList c)

/-- The word of a secret key: the public key, then the key `k_F`. -/
def skWord {κ : ℕ} (m : MPKt D κ) (k : Keyt D) : List Bool := ringsWord D (mpkList m ++ keyList k)

/-! ### Lengths -/

/-- The number of ring elements of a master public key. -/
def nMPK (κ : ℕ) : ℕ :=
  2 * (D.mb + D.K) + 2 * D.b * (4 * D.K) + κ * (2 * D.K) + 4 * D.K + κ * (16 * D.K ^ 3) +
    D.b * (16 * D.K ^ 3) + 2

/-- The number of ring elements of a ciphertext. -/
def nCT (κ : ℕ) : ℕ :=
  (D.mb + D.K) + 2 * D.b * (2 * D.K) + D.b * (8 * D.K ^ 3) + κ * (2 * D.K) + κ * (8 * D.K ^ 3) +
    2 * D.K + 1

/-- The number of ring elements of a key. -/
def nKey : ℕ := 2 ^ D.b * (D.mb + D.K) + 2 ^ D.b * (2 * D.b) * (2 * D.K) + 2 * D.K

variable {D}

@[simp] theorem length_cols (τ : ℕ) : (cols τ).length = 2 * τ := by
  simp [cols, List.length_flatMap]; ring

@[simp] theorem length_bcolsOf (m τ : ℕ) : (bcolsOf m τ).length = m + τ := by simp [bcolsOf]

@[simp] theorem length_jhs : (jhs D).length = 2 * D.b := by
  simp [jhs, List.length_flatMap]; ring

@[simp] theorem length_rowL (v : Col (setting D).τ → Rg D) : (rowL v).length = 2 * D.K := by
  simp [rowL, -setting_τ]; rfl

@[simp] theorem length_matL (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) :
    (matL A).length = 4 * D.K := by
  simp [matL, List.length_flatMap]; ring

@[simp] theorem length_adL (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) :
    (adL Ad).length = 16 * D.K ^ 3 := by
  simp [adL, List.length_flatMap]; ring

@[simp] theorem length_cdL (cd : Dig (setting D).τ → Col (setting D).τ → Rg D) :
    (cdL cd).length = 8 * D.K ^ 3 := by
  simp [cdL, List.length_flatMap]; ring

theorem length_mpkList {κ : ℕ} (m : MPKt D κ) : (mpkList m).length = nMPK D κ := by
  simp [-setting_τ, mpkList, nMPK, List.length_flatMap]; simp only [setting_τ]; ring

theorem length_mskList {κ : ℕ} (s : MSKt D κ) :
    (mskList s).length = nMPK D κ + D.mb * D.K := by
  simp [-setting_τ, mskList, length_mpkList, List.length_flatMap]; exact Or.inl rfl

theorem length_ctList {κ : ℕ} (c : CTt D κ) : (ctList c).length = nCT D κ := by
  simp [-setting_τ, ctList, nCT, List.length_flatMap]; simp only [setting_τ]; ring

theorem length_keyList (k : Keyt D) : (keyList k).length = nKey D := by
  simp [-setting_τ, keyList, nKey, List.length_flatMap]; ring

theorem length_ringsWord (xs : List (Rg D)) : (ringsWord D xs).length = xs.length * (D.N * D.K) := by
  induction xs with
  | nil => simp [ringsWord, unchunk]
  | cons a xs ih =>
    simp only [ringsWord, unchunk, List.flatMap_cons, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]
    have : ∀ ys : List ℕ, (ys.flatMap (Component.bitsBE D.K)).length = ys.length * D.K := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys ihy => simp [List.flatMap_cons, ihy, Component.bitsBE]; ring
    rw [this]; simp; ring

end

end AdvancedCryptography.ExpLUT.Arch
