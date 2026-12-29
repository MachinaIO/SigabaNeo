import PE.ExpLUT.Words

/-!
# Positions in the words of the ExpLUT circuit

Index lemmas for the lists of ring elements `mpkList`, `ctList` and `keyList`
(`PE.ExpLUT.Words`): which entry of a master public key, a ciphertext or a key sits at which
position (`List.getD` with default `0`), for generic dimensions `D : Dims` and `κ` positions.

Index maps (`K = D.K`):

* `colIdx (r, i) = r K + i` for gadget columns `Col K` (the order of `cols`);
* `bIdx (inl w) = w`, `bIdx (inr i) = mb + i` for `BCol (Wb D) K` (the order of `bcolsOf`);
* `jIdx (t, s) = 2 t + s` for helpers `Jh D` (the order of `jhs`);
* `adIdx a j ri c = a (2K)³ + colIdx j (2K)² + colIdx ri (2K) + colIdx c` (the order of `adL`,
  whose entry there is `Ad (ri.1, j, ri.2) a c`);
* `cdIdx j ri c = colIdx j (2K)² + colIdx ri (2K) + colIdx c` (the order of `cdL`, whose entry
  there is `cd (ri.1, j, ri.2) c`).

Block sizes: `nBC = mb + K`, `nC2 = 2K`, `nM4 = 4K`, `nAD = 16 K³`, `nCD = 8 K³`, `nJ2 = 2b`.
Offsets: `oH`, `oa`, `oA0`, `oAin`, `oAaut`, `od` (master public key), `ch`, `cca`, `ccb`,
`cci`, `cc0`, `ccm` (ciphertext), `kE`, `kL` (key).

Sum reindexing (for dot products over the word): `sum_col_eq_range`, `sum_bcol_eq_range`,
`sum_jh_eq_range` turn a sum over `Col K`, `BCol (Wb D) K` or `Jh D` into a sum over
`Finset.range` of the block size, for any `g : ℕ → M` that agrees with the summand along the
index map; the general form is `sum_eq_range_of_equiv`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Dim Cslib Matrix

noncomputable section

/-! ### Generic list facts -/

section Generic

variable {α β : Type*}

theorem length_flatMap_uniform (L : List β) {f : β → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) : (L.flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, hf, ih]; ring

/-- Entry `i n + j` of a concatenation of blocks of uniform length `n` is entry `j` of block
`i`. -/
theorem getD_flatMap_uniform (L : List β) {f : β → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) (d : α) {i j : ℕ} (hi : i < L.length) (hj : j < n) :
    (L.flatMap f).getD (i * n + j) d = (f L[i]).getD j d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hf]; exact hj)
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith), hf,
        show (i + 1) * n + j - n = i * n + j by rw [Nat.succ_mul]; omega]
      simpa using ih (by simpa using hi)

theorem getD_fins_flatMap {m : ℕ} {f : Fin m → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) (d : α) (i : Fin m) {j : ℕ} (hj : j < n) :
    ((List.finRange m).flatMap f).getD (i * n + j) d = (f i).getD j d := by
  rw [getD_flatMap_uniform _ hf d (by simp) hj]
  simp

theorem getD_fins_map_RunDecWords {m : ℕ} (f : Fin m → α) (d : α) (i : Fin m) :
    ((List.finRange m).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD]

/-- Skip a prefix of known length. -/
theorem getD_append_of {l₁ l₂ : List α} {o : ℕ} (h : l₁.length = o) (d : α) (r : ℕ) :
    (l₁ ++ l₂).getD (o + r) d = l₂.getD r d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem getD_append_lt {l₁ l₂ : List α} (d : α) {r : ℕ} (h : r < l₁.length) :
    (l₁ ++ l₂).getD r d = l₁.getD r d :=
  List.getD_append _ _ _ _ h

theorem mul_add_lt_mul {i m j n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  calc i * n + j < i * n + n := by omega
    _ = (i + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right _ hi

end Generic

/-! ### Index maps and sizes -/

/-- The position of a gadget column `(r, i)`: `r τ + i`. -/
def colIdx {τ : ℕ} (c : Col τ) : ℕ := c.1 * τ + c.2

/-- The position of a column of `B`: `w` for `inl w`, `m + i` for `inr i`. -/
def bIdx {m τ : ℕ} : BCol (Fin m) τ → ℕ
  | .inl w => w
  | .inr i => m + i

variable {D : Dims} {κ : ℕ}

/-- The position of a helper `(t, s)`: `2 t + s`. -/
def jIdx (j : Jh D) : ℕ := j.1 * 2 + j.2

variable (D) in
/-- `mb + K`: the columns of `B`. -/
def nBC : ℕ := D.mb + D.K
variable (D) in
/-- `2K`: the gadget columns. -/
def nC2 : ℕ := 2 * D.K
variable (D) in
/-- `4K`: a `2 × 2K` matrix. -/
def nM4 : ℕ := 4 * D.K
variable (D) in
/-- `16 K³`: a tensor `adL`. -/
def nAD : ℕ := 16 * D.K ^ 3
variable (D) in
/-- `8 K³`: a tensor `cdL`. -/
def nCD : ℕ := 8 * D.K ^ 3
variable (D) in
/-- `2b`: the helpers. -/
def nJ2 : ℕ := 2 * D.b

/-- The position in a tensor `adL` of `Ad (ri.1, j, ri.2) a c`. -/
def adIdx (a : Fin 2) (j ri c : Col D.K) : ℕ :=
  a * (nC2 D * nC2 D * nC2 D) + colIdx j * (nC2 D * nC2 D) + colIdx ri * nC2 D + colIdx c

/-- The position in a tensor `cdL` of `cd (ri.1, j, ri.2) c`. -/
def cdIdx (j ri c : Col D.K) : ℕ :=
  colIdx j * (nC2 D * nC2 D) + colIdx ri * nC2 D + colIdx c

theorem nAD_eq : nAD D = 2 * (nC2 D * nC2 D * nC2 D) := by simp only [nAD, nC2]; ring
theorem nCD_eq : nCD D = nC2 D * nC2 D * nC2 D := by simp only [nCD, nC2]; ring

theorem colIdx_lt (c : Col D.K) : colIdx c < nC2 D := by
  simpa [nC2, colIdx] using mul_add_lt_mul c.1.isLt c.2.isLt

theorem bIdx_lt (c : BCol (Wb D) D.K) : bIdx c < nBC D := by
  cases c with
  | inl w => simp [bIdx, nBC]; omega
  | inr i => simp [bIdx, nBC]

theorem jIdx_lt (j : Jh D) : jIdx j < nJ2 D := by
  simpa [nJ2, jIdx, mul_comm] using mul_add_lt_mul j.1.isLt j.2.isLt

theorem cdIdx_lt (j ri c : Col D.K) : cdIdx j ri c < nCD D := by
  rw [nCD_eq, cdIdx, Nat.add_assoc, Nat.mul_assoc]
  exact mul_add_lt_mul (colIdx_lt j) (mul_add_lt_mul (colIdx_lt ri) (colIdx_lt c))

theorem adIdx_lt (a : Fin 2) (j ri c : Col D.K) : adIdx a j ri c < nAD D := by
  rw [nAD_eq, adIdx, Nat.add_assoc, Nat.add_assoc]
  refine mul_add_lt_mul a.isLt ?_
  rw [← Nat.add_assoc, ← nCD_eq]
  exact cdIdx_lt j ri c

theorem colIdx_injective : Function.Injective (colIdx (τ := D.K)) := by
  rintro ⟨r, i⟩ ⟨r', i'⟩ h
  simp only [colIdx] at h
  have hK := D.K_pos
  have h1 : (r : ℕ) = r' := by
    have := r.isLt; have := r'.isLt; have := i.isLt; have := i'.isLt
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases r' with ⟨_ | _ | _, _⟩ <;> simp at h ⊢ <;> omega
  have h2 : (i : ℕ) = i' := by rw [h1] at h; omega
  rw [Fin.ext h1, Fin.ext h2]

theorem bIdx_injective : Function.Injective (bIdx (m := D.mb) (τ := D.K)) := by
  rintro (w | i) (w' | i') h <;> simp only [bIdx] at h
  · rw [Fin.ext h]
  · omega
  · omega
  · rw [Fin.ext (by omega : (i : ℕ) = i')]

theorem jIdx_injective : Function.Injective (jIdx (D := D)) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  simp only [jIdx] at h
  rw [Fin.ext (by omega : (t : ℕ) = t'), Fin.ext (by omega : (s : ℕ) = s')]

/-! ### The enumerations -/

theorem getD_cols (d : Col D.K) (c : Col D.K) : (cols D.K).getD (colIdx c) d = c := by
  rw [cols, colIdx, getD_fins_flatMap (n := D.K) (by simp) d c.1 c.2.isLt, getD_fins_map_RunDecWords]

theorem getD_bcolsOf (d : BCol (Wb D) D.K) (c : BCol (Wb D) D.K) :
    (bcolsOf D.mb D.K).getD (bIdx c) d = c := by
  cases c with
  | inl w =>
    rw [bcolsOf, bIdx, getD_append_lt _ (by simp), getD_fins_map_RunDecWords]
  | inr i =>
    rw [bcolsOf, bIdx, getD_append_of (by simp), getD_fins_map_RunDecWords]

theorem getD_jhs (d : Jh D) (j : Jh D) : (jhs D).getD (jIdx j) d = j := by
  rw [jhs, jIdx, getD_fins_flatMap (n := 2) (by simp) d j.1 j.2.isLt, getD_fins_map_RunDecWords]

theorem getD_map_cols {α : Type*} (f : Col D.K → α) (d : α) (c : Col D.K) :
    ((cols D.K).map f).getD (colIdx c) d = f c := by
  have hc : colIdx c < (cols D.K).length := by simpa [nC2] using colIdx_lt c
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  congr 1
  have := getD_cols c c
  rwa [List.getD_eq_getElem _ _ hc] at this

theorem getD_map_bcolsOf {α : Type*} (f : BCol (Wb D) D.K → α) (d : α) (c : BCol (Wb D) D.K) :
    ((bcolsOf D.mb D.K).map f).getD (bIdx c) d = f c := by
  have hc : bIdx c < (bcolsOf D.mb D.K).length := by simpa [nBC] using bIdx_lt c
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  congr 1
  have := getD_bcolsOf c c
  rwa [List.getD_eq_getElem _ _ hc] at this

theorem getD_flatMap_jhs {α : Type*} {f : Jh D → List α} {n : ℕ} (hf : ∀ x, (f x).length = n)
    (d : α) (j : Jh D) {r : ℕ} (hr : r < n) :
    ((jhs D).flatMap f).getD (jIdx j * n + r) d = (f j).getD r d := by
  have hj : jIdx j < (jhs D).length := by simpa [nJ2] using jIdx_lt j
  rw [getD_flatMap_uniform _ hf d hj hr]
  congr 2
  have := getD_jhs j j
  rwa [List.getD_eq_getElem _ _ hj] at this

theorem getD_flatMap_cols {α : Type*} {f : Col D.K → List α} {n : ℕ}
    (hf : ∀ x, (f x).length = n) (d : α) (c : Col D.K) {r : ℕ} (hr : r < n) :
    ((cols D.K).flatMap f).getD (colIdx c * n + r) d = (f c).getD r d := by
  have hc : colIdx c < (cols D.K).length := by simpa [nC2] using colIdx_lt c
  rw [getD_flatMap_uniform _ hf d hc hr]
  congr 2
  have := getD_cols c c
  rwa [List.getD_eq_getElem _ _ hc] at this

/-! ### Rows, matrices and tensors -/

theorem getD_rowL (v : Col D.K → Rg D) (c : Col D.K) : (rowL (D := D) v).getD (colIdx c) 0 = v c :=
  getD_map_cols v 0 c

theorem getD_matL (A : Matrix (Fin 2) (Col D.K) (Rg D)) (a : Fin 2) (c : Col D.K) :
    (matL (D := D) A).getD (a * nC2 D + colIdx c) 0 = A a c := by
  exact (getD_fins_flatMap (f := fun x => rowL (D := D) (A x)) (n := nC2 D)
    (fun x => length_rowL _) 0 a (colIdx_lt c)).trans (getD_rowL _ c)

theorem getD_cdL (cd : Dig D.K → Col D.K → Rg D) (j ri c : Col D.K) :
    (cdL (D := D) cd).getD (cdIdx j ri c) 0 = cd (ri.1, j, ri.2) c := by
  have hl : ∀ x : Col D.K, ((cols D.K).map fun c => cd (x.1, j, x.2) c).length = nC2 D := by
    intro x; simp [nC2]
  unfold cdL
  dsimp only [setting_τ]
  rw [cdIdx, Nat.add_assoc]
  rw [getD_flatMap_cols (n := nC2 D * nC2 D) (fun x => by
      rw [length_flatMap_uniform (n := nC2 D) _ (fun y => by simp [nC2])]; simp [nC2]) 0 j
      (mul_add_lt_mul (colIdx_lt ri) (colIdx_lt c))]
  rw [getD_flatMap_cols (n := nC2 D) (fun x => by simp [nC2]) 0 ri (colIdx_lt c)]
  exact getD_map_cols _ 0 c

theorem getD_adL (Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)) (a : Fin 2) (j ri c : Col D.K) :
    (adL (D := D) Ad).getD (adIdx a j ri c) 0 = Ad (ri.1, j, ri.2) a c := by
  unfold adL
  dsimp only [setting_τ]
  rw [adIdx, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (colIdx j * _)]
  rw [getD_fins_flatMap (n := nC2 D * nC2 D * nC2 D) (fun x => by
      rw [length_flatMap_uniform (n := nC2 D * nC2 D) _ (fun y => by
        rw [length_flatMap_uniform (n := nC2 D) _ (fun z => by simp [nC2])]; simp [nC2])]
      simp [nC2]; ring) 0 a (by rw [← nCD_eq]; exact cdIdx_lt j ri c)]
  exact getD_cdL (fun dg col => Ad dg a col) j ri c

theorem length_rowL' (v : Col D.K → Rg D) : (rowL (D := D) v).length = nC2 D :=
  length_rowL v
theorem length_matL' (A : Matrix (Fin 2) (Col D.K) (Rg D)) : (matL (D := D) A).length = nM4 D :=
  length_matL A
theorem length_adL' (Ad : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)) :
    (adL (D := D) Ad).length = nAD D :=
  length_adL Ad
theorem length_cdL' (cd : Dig D.K → Col D.K → Rg D) : (cdL (D := D) cd).length = nCD D :=
  length_cdL cd

/-! ### Offsets -/

variable (D κ) in
/-- Start of the helpers `H` in `mpkList`. -/
def oH : ℕ := 2 * nBC D
variable (D κ) in
/-- Start of the rows `a_t` in `mpkList`. -/
def oa : ℕ := oH D + nJ2 D * nM4 D
variable (D κ) in
/-- Start of `A₀` in `mpkList`. -/
def oA0 : ℕ := oa D + κ * nC2 D
variable (D κ) in
/-- Start of the tensors `A^in_t` in `mpkList`. -/
def oAin : ℕ := oA0 D κ + nM4 D
variable (D κ) in
/-- Start of the tensors `A^aut_t` in `mpkList`. -/
def oAaut : ℕ := oAin D κ + κ * nAD D
variable (D κ) in
/-- Position of `d₀` in `mpkList` (`d₁` follows). -/
def od : ℕ := oAaut D κ + D.b * nAD D

variable (D) in
/-- Start of the helper encodings `h` in `ctList`. -/
def ch : ℕ := nBC D
variable (D) in
/-- Start of the tensors `c^aut_t` in `ctList`. -/
def cca : ℕ := ch D + nJ2 D * nC2 D
variable (D) in
/-- Start of the rows `cinBot_t` in `ctList`. -/
def ccb : ℕ := cca D + D.b * nCD D
variable (D κ) in
/-- Start of the tensors `c^in_t` in `ctList`. -/
def cci : ℕ := ccb D + κ * nC2 D
variable (D κ) in
/-- Start of `c₀` in `ctList`. -/
def cc0 : ℕ := cci D κ + κ * nCD D
variable (D κ) in
/-- Position of `c_m` in `ctList`. -/
def ccm : ℕ := cc0 D κ + nC2 D

variable (D) in
/-- Start of the helper columns `(i, k, c)` in `keyList`. -/
def kE : ℕ := 2 ^ D.b * nBC D
variable (D) in
/-- Start of the last `2K` columns in `keyList`. -/
def kL : ℕ := kE D + 2 ^ D.b * (nJ2 D * nC2 D)

/-! ### The master public key -/

section MPK

variable (m : MPKt D κ)

theorem length_mpk_B : ((fins 2).flatMap (fun a => (bcols D).map (m.B a))).length = 2 * nBC D := by
  exact (length_flatMap_uniform (f := fun a => (bcols D).map (m.B a)) (n := nBC D) _
    (fun x => by simp only [List.length_map, length_bcolsOf]; rfl)).trans (by simp)

theorem length_mpk_H : ((jhs D).flatMap (fun k => matL (m.H k))).length = nJ2 D * nM4 D := by
  exact (length_flatMap_uniform (f := fun k => matL (m.H k)) (n := nM4 D) _
    (fun x => length_matL _)).trans (by simp [nJ2])

theorem length_mpk_a : ((fins κ).flatMap (fun t => rowL (m.a t))).length = κ * nC2 D := by
  exact (length_flatMap_uniform (f := fun t => rowL (m.a t)) (n := nC2 D) _
    (fun x => length_rowL _)).trans (by simp)

theorem length_mpk_Ain : ((fins κ).flatMap (fun t => adL (m.Ain t))).length = κ * nAD D := by
  exact (length_flatMap_uniform (f := fun t => adL (m.Ain t)) (n := nAD D) _
    (fun x => length_adL _)).trans (by simp)

theorem length_mpk_Aaut : ((fins D.b).flatMap (fun t => adL (m.Aaut t))).length = D.b * nAD D := by
  exact (length_flatMap_uniform (f := fun t => adL (m.Aaut t)) (n := nAD D) _
    (fun x => length_adL _)).trans (by simp)

/-- `mpkList` as a right-nested concatenation of its blocks. -/
theorem mpkList_eq : mpkList m =
    (fins 2).flatMap (fun a => (bcols D).map (m.B a)) ++ ((jhs D).flatMap (fun k => matL (m.H k)) ++
      ((fins κ).flatMap (fun t => rowL (m.a t)) ++ (matL m.A0 ++
        ((fins κ).flatMap (fun t => adL (m.Ain t)) ++
          ((fins D.b).flatMap (fun t => adL (m.Aaut t)) ++ [m.d 0, m.d 1]))))) := by
  simp only [mpkList, List.append_assoc]

theorem getD_mpkList_B (a : Fin 2) (col : BCol (Wb D) D.K) :
    (mpkList m).getD (a * nBC D + bIdx col) 0 = m.B a col := by
  rw [mpkList_eq, getD_append_lt _ (by rw [length_mpk_B]; exact mul_add_lt_mul a.isLt (bIdx_lt col))]
  exact (getD_fins_flatMap (f := fun a => (bcols D).map (m.B a)) (n := nBC D)
    (fun x => by simp only [List.length_map, length_bcolsOf]; rfl) 0 a (bIdx_lt col)).trans
    (getD_map_bcolsOf _ 0 col)

theorem getD_mpkList_H (j : Jh D) (a : Fin 2) (col : Col D.K) :
    (mpkList m).getD (oH D + jIdx j * nM4 D + a * nC2 D + colIdx col) 0 = m.H j a col := by
  have hr : a * nC2 D + colIdx col < nM4 D := by
    have := mul_add_lt_mul a.isLt (colIdx_lt col); simp only [nM4, nC2] at this ⊢; omega
  rw [mpkList_eq, Nat.add_assoc, Nat.add_assoc, oH, getD_append_of (length_mpk_B m),
    getD_append_lt _ (by rw [length_mpk_H]; exact mul_add_lt_mul (jIdx_lt j) hr)]
  exact (getD_flatMap_jhs (f := fun k => matL (m.H k)) (fun x => length_matL _) 0 j hr).trans
    (getD_matL _ a col)

theorem getD_mpkList_a (t : Fin κ) (col : Col D.K) :
    (mpkList m).getD (oa D + t * nC2 D + colIdx col) 0 = m.a t col := by
  rw [mpkList_eq, oa, oH, Nat.add_assoc, Nat.add_assoc, getD_append_of (length_mpk_B m),
    getD_append_of (length_mpk_H m),
    getD_append_lt _ (by rw [length_mpk_a]; exact mul_add_lt_mul t.isLt (colIdx_lt col))]
  exact (getD_fins_flatMap (f := fun t => rowL (m.a t)) (fun x => length_rowL _) 0 t
    (colIdx_lt col)).trans (getD_rowL _ col)

theorem getD_mpkList_A0 (a : Fin 2) (col : Col D.K) :
    (mpkList m).getD (oA0 D κ + a * nC2 D + colIdx col) 0 = m.A0 a col := by
  have hr : a * nC2 D + colIdx col < nM4 D := by
    have := mul_add_lt_mul a.isLt (colIdx_lt col); simp only [nM4, nC2] at this ⊢; omega
  rw [mpkList_eq, oA0, oa, oH]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_lt _ (by rw [length_matL]; exact hr)]
  exact getD_matL _ a col

theorem getD_mpkList_Ain (t : Fin κ) (a : Fin 2) (j ri col : Col D.K) :
    (mpkList m).getD (oAin D κ + t * nAD D + adIdx a j ri col) 0 = m.Ain t (ri.1, j, ri.2) a col := by
  rw [mpkList_eq, oAin, oA0, oa, oH]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := nM4 D) (length_matL m.A0),
    getD_append_lt _ (by rw [length_mpk_Ain]; exact mul_add_lt_mul t.isLt (adIdx_lt a j ri col))]
  exact (getD_fins_flatMap (f := fun t => adL (m.Ain t)) (fun x => length_adL _) 0 t
    (adIdx_lt a j ri col)).trans (getD_adL _ a j ri col)

theorem getD_mpkList_Aaut (t : Fin D.b) (a : Fin 2) (j ri col : Col D.K) :
    (mpkList m).getD (oAaut D κ + t * nAD D + adIdx a j ri col) 0 =
      m.Aaut t (ri.1, j, ri.2) a col := by
  rw [mpkList_eq, oAaut, oAin, oA0, oa, oH]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := nM4 D) (length_matL m.A0),
    getD_append_of (length_mpk_Ain m),
    getD_append_lt _ (by rw [length_mpk_Aaut]; exact mul_add_lt_mul t.isLt (adIdx_lt a j ri col))]
  exact (getD_fins_flatMap (f := fun t => adL (m.Aaut t)) (fun x => length_adL _) 0 t
    (adIdx_lt a j ri col)).trans (getD_adL _ a j ri col)

theorem getD_mpkList_d0 : (mpkList m).getD (od D κ) 0 = m.d 0 := by
  rw [mpkList_eq, od, oAaut, oAin, oA0, oa, oH, ← Nat.add_zero (_ + D.b * nAD D)]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := nM4 D) (length_matL m.A0),
    getD_append_of (length_mpk_Ain m), getD_append_of (length_mpk_Aaut m)]
  rfl

theorem getD_mpkList_d1 : (mpkList m).getD (od D κ + 1) 0 = m.d 1 := by
  rw [mpkList_eq, od, oAaut, oAin, oA0, oa, oH]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := nM4 D) (length_matL m.A0),
    getD_append_of (length_mpk_Ain m), getD_append_of (length_mpk_Aaut m)]
  rfl

end MPK

/-! ### Ciphertexts -/

section CT

variable (c : CTt D κ)

theorem length_ct_h : ((jhs D).flatMap (fun k => rowL (c.h k))).length = nJ2 D * nC2 D := by
  exact (length_flatMap_uniform (f := fun k => rowL (c.h k)) (n := nC2 D) _
    (fun x => length_rowL _)).trans (by simp [nJ2])

theorem length_ct_caut : ((fins D.b).flatMap (fun t => cdL (c.caut t))).length = D.b * nCD D := by
  exact (length_flatMap_uniform (f := fun t => cdL (c.caut t)) (n := nCD D) _
    (fun x => length_cdL _)).trans (by simp)

theorem length_ct_cinBot : ((fins κ).flatMap (fun t => rowL (c.cinBot t))).length = κ * nC2 D := by
  exact (length_flatMap_uniform (f := fun t => rowL (c.cinBot t)) (n := nC2 D) _
    (fun x => length_rowL _)).trans (by simp)

theorem length_ct_cin : ((fins κ).flatMap (fun t => cdL (c.cin t))).length = κ * nCD D := by
  exact (length_flatMap_uniform (f := fun t => cdL (c.cin t)) (n := nCD D) _
    (fun x => length_cdL _)).trans (by simp)

/-- `ctList` as a right-nested concatenation of its blocks. -/
theorem ctList_eq : ctList c =
    (bcols D).map c.b ++ ((jhs D).flatMap (fun k => rowL (c.h k)) ++
      ((fins D.b).flatMap (fun t => cdL (c.caut t)) ++
        ((fins κ).flatMap (fun t => rowL (c.cinBot t)) ++
          ((fins κ).flatMap (fun t => cdL (c.cin t)) ++ (rowL c.c0 ++ [c.cm]))))) := by
  simp only [ctList, List.append_assoc]

theorem getD_ctList_b (col : BCol (Wb D) D.K) : (ctList c).getD (bIdx col) 0 = c.b col := by
  rw [ctList_eq, getD_append_lt _ (by
    simp only [List.length_map, length_bcolsOf]; exact bIdx_lt col)]
  exact getD_map_bcolsOf _ 0 col

theorem getD_ctList_h (j : Jh D) (col : Col D.K) :
    (ctList c).getD (ch D + jIdx j * nC2 D + colIdx col) 0 = c.h j col := by
  rw [ctList_eq, ch]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_lt _ (by rw [length_ct_h]; exact mul_add_lt_mul (jIdx_lt j) (colIdx_lt col))]
  exact (getD_flatMap_jhs (f := fun k => rowL (c.h k)) (fun x => length_rowL _) 0 j
    (colIdx_lt col)).trans (getD_rowL _ col)

theorem getD_ctList_caut (t : Fin D.b) (j ri col : Col D.K) :
    (ctList c).getD (cca D + t * nCD D + cdIdx j ri col) 0 = c.caut t (ri.1, j, ri.2) col := by
  rw [ctList_eq, cca, ch]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_of (length_ct_h c),
    getD_append_lt _ (by rw [length_ct_caut]; exact mul_add_lt_mul t.isLt (cdIdx_lt j ri col))]
  exact (getD_fins_flatMap (f := fun t => cdL (c.caut t)) (fun x => length_cdL _) 0 t
    (cdIdx_lt j ri col)).trans (getD_cdL _ j ri col)

theorem getD_ctList_cinBot (t : Fin κ) (col : Col D.K) :
    (ctList c).getD (ccb D + t * nC2 D + colIdx col) 0 = c.cinBot t col := by
  rw [ctList_eq, ccb, cca, ch]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_of (length_ct_h c), getD_append_of (length_ct_caut c),
    getD_append_lt _ (by rw [length_ct_cinBot]; exact mul_add_lt_mul t.isLt (colIdx_lt col))]
  exact (getD_fins_flatMap (f := fun t => rowL (c.cinBot t)) (fun x => length_rowL _) 0 t
    (colIdx_lt col)).trans (getD_rowL _ col)

theorem getD_ctList_cin (t : Fin κ) (j ri col : Col D.K) :
    (ctList c).getD (cci D κ + t * nCD D + cdIdx j ri col) 0 = c.cin t (ri.1, j, ri.2) col := by
  rw [ctList_eq, cci, ccb, cca, ch]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_of (length_ct_h c), getD_append_of (length_ct_caut c),
    getD_append_of (length_ct_cinBot c),
    getD_append_lt _ (by rw [length_ct_cin]; exact mul_add_lt_mul t.isLt (cdIdx_lt j ri col))]
  exact (getD_fins_flatMap (f := fun t => cdL (c.cin t)) (fun x => length_cdL _) 0 t
    (cdIdx_lt j ri col)).trans (getD_cdL _ j ri col)

theorem getD_ctList_c0 (col : Col D.K) :
    (ctList c).getD (cc0 D κ + colIdx col) 0 = c.c0 col := by
  rw [ctList_eq, cc0, cci, ccb, cca, ch]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_of (length_ct_h c), getD_append_of (length_ct_caut c),
    getD_append_of (length_ct_cinBot c), getD_append_of (length_ct_cin c),
    getD_append_lt _ (by rw [length_rowL]; exact colIdx_lt col)]
  exact getD_rowL _ col

theorem getD_ctList_cm : (ctList c).getD (ccm D κ) 0 = c.cm := by
  rw [ctList_eq, ccm, cc0, cci, ccb, cca, ch, ← Nat.add_zero (_ + nC2 D)]
  simp only [Nat.add_assoc]
  rw [getD_append_of (o := nBC D) (by simp only [List.length_map, length_bcolsOf]; rfl),
    getD_append_of (length_ct_h c), getD_append_of (length_ct_caut c),
    getD_append_of (length_ct_cinBot c), getD_append_of (length_ct_cin c),
    getD_append_of (o := nC2 D) (length_rowL c.c0)]
  rfl

end CT

/-! ### Keys -/

section Key

variable (k : Keyt D)

theorem length_key_B :
    ((fins (2 ^ D.b)).flatMap (fun i => (bcolsOf D.mb D.K).map fun c => k (.inl (i, c)))).length =
      2 ^ D.b * nBC D := by
  rw [length_flatMap_uniform (n := nBC D) _ (fun x => by simp [nBC])]; simp

theorem length_key_E :
    ((fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
      (cols D.K).map fun c => k (.inr (.inl (i, j, c))))).length = 2 ^ D.b * (nJ2 D * nC2 D) := by
  rw [length_flatMap_uniform (n := nJ2 D * nC2 D) _ (fun x => by
    rw [length_flatMap_uniform (n := nC2 D) _ (fun y => by simp [nC2])]; simp [nJ2])]
  simp

/-- `keyList` as a right-nested concatenation of its blocks. -/
theorem keyList_eq : keyList k =
    (fins (2 ^ D.b)).flatMap (fun i => (bcolsOf D.mb D.K).map fun c => k (.inl (i, c))) ++
      ((fins (2 ^ D.b)).flatMap (fun i => (jhs D).flatMap fun j =>
        (cols D.K).map fun c => k (.inr (.inl (i, j, c)))) ++
      (cols D.K).map fun c => k (.inr (.inr c))) := by
  simp only [keyList, List.append_assoc]

theorem getD_keyList_B (i : Fin (2 ^ D.b)) (col : BCol (Wb D) D.K) :
    (keyList k).getD (i * nBC D + bIdx col) 0 = k (.inl (i, col)) := by
  rw [keyList_eq, getD_append_lt _ (by rw [length_key_B]; exact mul_add_lt_mul i.isLt (bIdx_lt col)),
    getD_fins_flatMap (n := nBC D) (fun x => by simp [nBC]) 0 i (bIdx_lt col),
    getD_map_bcolsOf]

theorem getD_keyList_E (i : Fin (2 ^ D.b)) (j : Jh D) (col : Col D.K) :
    (keyList k).getD (kE D + i * (nJ2 D * nC2 D) + jIdx j * nC2 D + colIdx col) 0 =
      k (.inr (.inl (i, j, col))) := by
  have hr : jIdx j * nC2 D + colIdx col < nJ2 D * nC2 D :=
    mul_add_lt_mul (jIdx_lt j) (colIdx_lt col)
  rw [keyList_eq, kE]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_key_B k),
    getD_append_lt _ (by rw [length_key_E]; exact mul_add_lt_mul i.isLt hr),
    getD_fins_flatMap (n := nJ2 D * nC2 D) (fun x => by
      rw [length_flatMap_uniform (n := nC2 D) _ (fun y => by simp [nC2])]; simp [nJ2]) 0 i hr,
    getD_flatMap_jhs (n := nC2 D) (fun x => by simp [nC2]) 0 j (colIdx_lt col),
    getD_map_cols]

theorem getD_keyList_L (col : Col D.K) :
    (keyList k).getD (kL D + colIdx col) 0 = k (.inr (.inr col)) := by
  rw [keyList_eq, kL, kE, Nat.add_assoc, getD_append_of (length_key_B k),
    getD_append_of (length_key_E k), getD_map_cols]

end Key

/-! ### Secret key words -/

theorem getD_mpkList_append_keyList_lt (m : MPKt D κ) (k : Keyt D) {r : ℕ} (hr : r < nMPK D κ) :
    (mpkList m ++ keyList k).getD r 0 = (mpkList m).getD r 0 :=
  getD_append_lt _ (by rw [length_mpkList]; exact hr)

theorem getD_mpkList_append_keyList_key (m : MPKt D κ) (k : Keyt D) (r : ℕ) :
    (mpkList m ++ keyList k).getD (nMPK D κ + r) 0 = (keyList k).getD r 0 :=
  getD_append_of (length_mpkList m) 0 r

/-! ### Sum reindexing -/

/-- **Reindexing a sum along an index map.** If `e : α ≃ Fin n` has values `idx`, a sum over `α`
equals a sum over `range n` of any `g` agreeing with the summand along `idx`. -/
theorem sum_eq_range_of_equiv {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ} (e : α ≃ Fin n)
    {idx : α → ℕ} (he : ∀ x, (e x : ℕ) = idx x) (f : α → M) (g : ℕ → M)
    (h : ∀ x, g (idx x) = f x) : ∑ x, f x = ∑ u ∈ Finset.range n, g u := by
  rw [Finset.sum_range]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [he, h])

/-- The gadget columns `Col K ≃ Fin (2K)`, along `colIdx`. -/
def colEquiv : Col D.K ≃ Fin (nC2 D) := finProdFinEquiv.trans (finCongr (by simp [nC2]))

theorem colEquiv_val (c : Col D.K) : (colEquiv c : ℕ) = colIdx c := by
  show (c.2 : ℕ) + D.K * c.1 = c.1 * D.K + c.2; ring

/-- The columns of `B`, `BCol (Wb D) K ≃ Fin (mb + K)`, along `bIdx`. -/
def bcolEquiv : BCol (Wb D) D.K ≃ Fin (nBC D) := finSumFinEquiv.trans (finCongr (by simp [nBC]))

theorem bcolEquiv_val (c : BCol (Wb D) D.K) : (bcolEquiv c : ℕ) = bIdx c := by
  cases c <;> rfl

/-- The helpers `Jh D ≃ Fin (2b)`, along `jIdx`. -/
def jhEquiv : Jh D ≃ Fin (nJ2 D) := finProdFinEquiv.trans (finCongr (by simp [nJ2]; ring))

theorem jhEquiv_val (j : Jh D) : (jhEquiv j : ℕ) = jIdx j := by
  show (j.2 : ℕ) + 2 * j.1 = j.1 * 2 + j.2; ring

theorem sum_col_eq_range {M : Type*} [AddCommMonoid M] (f : Col D.K → M) (g : ℕ → M)
    (h : ∀ c, g (colIdx c) = f c) : ∑ c, f c = ∑ u ∈ Finset.range (nC2 D), g u :=
  sum_eq_range_of_equiv colEquiv colEquiv_val f g h

theorem sum_bcol_eq_range {M : Type*} [AddCommMonoid M] (f : BCol (Wb D) D.K → M) (g : ℕ → M)
    (h : ∀ c, g (bIdx c) = f c) : ∑ c, f c = ∑ u ∈ Finset.range (nBC D), g u :=
  sum_eq_range_of_equiv bcolEquiv bcolEquiv_val f g h

theorem sum_jh_eq_range {M : Type*} [AddCommMonoid M] (f : Jh D → M) (g : ℕ → M)
    (h : ∀ j, g (jIdx j) = f j) : ∑ j, f j = ∑ u ∈ Finset.range (nJ2 D), g u :=
  sum_eq_range_of_equiv jhEquiv jhEquiv_val f g h

end

end AdvancedCryptography.ExpLUT.Arch
