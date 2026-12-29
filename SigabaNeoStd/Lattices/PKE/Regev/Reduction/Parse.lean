import SigabaNeoStd.Lattices.PKE.Regev.Component
import SigabaNeoStd.Lattices.PKE.Regev.Registry

/-!
# Parsing the Regev instance word

`parseSample` (`SigabaNeoStd.Lattices.PKE.Regev.Component`) recovers the public pair from the LWE instance
word `Regev.Math.instanceWord` (`parseSample_instanceWord`), and the instance word has an explicit
polynomial length bound (`instanceWord_length_le`).
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- The entries of a matrix in row-major order as natural numbers: entry `k` is
`A (k / n) (k % n)`. -/
def matEntries {m n K : ℕ} (A : Regev.Math.Mat m n K) : List ℕ :=
  (List.ofFn fun i => (List.ofFn (A i)).map ZMod.val).flatten

/-- An explicit polynomial bound on the length of the instance word. -/
def instanceBound (m n K : ℕ) : ℕ := 8 * (m + 1) * (n + 1) * (K + 2)

/-! ### Framing -/

theorem unframeW_frame_append (x y : List Bool) : unframeW (frame x ++ y) = (x, y) := by
  induction x with
  | nil => simp [frame, unframeW]
  | cons b x ih =>
    have h : frame (b :: x) ++ y = true :: b :: (frame x ++ y) := by simp [frame]
    rw [h, unframeW, ih]

theorem unframeN_encList_append {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (y : List Bool) : unframeN l.length (encList enc l ++ y) = l.map enc := by
  induction l with
  | nil => simp [unframeN]
  | cons a l ih =>
    simp only [List.length_cons, encList_cons, List.append_assoc, unframeN,
      unframeW_frame_append, ih, List.map_cons]

theorem unframeN_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    unframeN l.length (encList enc l) = l.map enc := by
  simpa using unframeN_encList_append enc l []

theorem ofBitsLE_bits (v : ℕ) : ofBitsLE v.bits = v := by
  induction v using Nat.binaryRec' with
  | zero => simp [ofBitsLE]
  | bit b v h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [ofBitsLE, List.foldr_cons] at ih ⊢
    rw [ih, Nat.bit_val]
    ring

/-! ### The instance word -/

/-- The rows of a matrix as lists of natural numbers. -/
def matRows {m n K : ℕ} (A : Regev.Math.Mat m n K) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (A i j).val

theorem instanceWord_eq {m n K : ℕ} (p : Regev.Math.Public m n K) :
    Regev.Math.instanceWord p =
      frame (encList (encList encNat) (matRows p.1)) ++
        encList encNat (List.ofFn fun i => (p.2 i).val) := by
  have hA : (List.ofFn fun i => List.ofFn fun j =>
      (expandModuleMatrix ((Regev.Math.embedMatrix m n K) p.1) i j).val) = matRows p.1 := by
    apply List.ext_getElem (by simp [matRows])
    intro i h1 h2
    simp only [List.getElem_ofFn, matRows]
    apply List.ext_getElem (by simp)
    intro j h3 h4
    simp [expandModuleMatrix, rotMatrix, Regev.Math.embedMatrix, finProdFinEquiv, Fin.divNat]
    rfl
  have hb : (List.ofFn fun c => (flattenPolyVec ((Regev.Math.embedVector m K) p.2) c).val) =
      List.ofFn fun i => (p.2 i).val := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [flattenPolyVec, Regev.Math.embedVector, finProdFinEquiv, Fin.divNat]
  simp only [Regev.Math.instanceWord, ModuleLWE.encodeSample, encPair_apply, ModuleSIS.encodeMatrix,
    SIS.encodeMatrix, hA, hb]
  rfl

theorem parseSample_instanceWord {m n K : ℕ} (p : Regev.Math.Public m n K) :
    parseSample m n K (Regev.Math.instanceWord p) =
      (matEntries p.1, (List.ofFn p.2).map ZMod.val) := by
  have hrows := unframeN_encList (encList encNat) (matRows p.1)
  have hb := unframeN_encList encNat (List.ofFn fun i => (p.2 i).val)
  rw [show (matRows p.1).length = m by simp [matRows]] at hrows
  rw [List.length_ofFn] at hb
  have hentry : ∀ (i : Fin m) (j : Fin n),
      ofBitsLE ((unframeN n (((matRows p.1).map (encList encNat)).getD ((i * n + j) / n) [])).getD
        ((i * n + j) % n) []) % 2 ^ K = (p.1 i j).val := by
    intro i j
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hdiv : (i * n + j : ℕ) / n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
    have hmod : (i * n + j : ℕ) % n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hrow := unframeN_encList encNat (List.ofFn fun j => (p.1 i j).val)
    rw [List.length_ofFn] at hrow
    have hget : ((matRows p.1).map (encList encNat)).getD i [] =
        encList encNat (List.ofFn fun j => (p.1 i j).val) := by
      simp [matRows, List.getD_eq_getElem?_getD]
    have hget' : ((List.ofFn fun j => (p.1 i j).val).map encNat).getD j [] =
        encNat (p.1 i j).val := by
      simp [List.getD_eq_getElem?_getD]
    rw [hdiv, hmod, hget, hrow, hget', encNat_apply, ofBitsLE_bits]
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  rw [instanceWord_eq]
  simp only [parseSample, unframeW_frame_append, hrows, hb]
  congr 1
  · rw [show (List.range (m * n)).map (fun k => ofBitsLE ((unframeN n
          (((matRows p.1).map (encList encNat)).getD (k / n) [])).getD (k % n) []) % 2 ^ K) =
        List.ofFn (fun k : Fin (m * n) => ofBitsLE ((unframeN n
          (((matRows p.1).map (encList encNat)).getD (k / n) [])).getD (k % n) []) % 2 ^ K) from
        List.ext_getElem (by simp) (fun k _ _ => by simp)]
    rw [List.ofFn_mul, matEntries]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    rw [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext j
    exact hentry i j
  · simp only [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext i
    simp [encNat_apply, ofBitsLE_bits, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-! ### Length bound -/

theorem frame_length (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [frame]
  | cons b w ih =>
    have h : frame (b :: w) = true :: b :: frame w := by simp [frame]
    rw [h, List.length_cons, List.length_cons, ih, List.length_cons]
    ring

theorem encList_length_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (c : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ c) : (encList enc l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, frame_length, List.length_cons]
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem bits_length_le {K : ℕ} (x : Regev.Math.Zq K) : (encNat x.val).length ≤ K := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (ZMod.val_lt x)

theorem instanceWord_length_le {m n K : ℕ} (p : Regev.Math.Public m n K) :
    (Regev.Math.instanceWord p).length ≤ instanceBound m n K := by
  rw [instanceWord_eq, List.length_append, frame_length]
  have hA : (encList (encList encNat) (matRows p.1)).length ≤ m * (2 * (n * (2 * K + 1)) + 1) := by
    have := encList_length_le (encList encNat) (matRows p.1) (n * (2 * K + 1)) (by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      have := encList_length_le encNat (List.ofFn fun j => (p.1 i j).val) K (by
        intro v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact bits_length_le _)
      simpa using this)
    simpa [matRows] using this
  have hb : (encList encNat (List.ofFn fun i => (p.2 i).val)).length ≤ m * (2 * K + 1) := by
    have := encList_length_le encNat (List.ofFn fun i => (p.2 i).val) K (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact bits_length_le _)
    simpa using this
  unfold instanceBound
  nlinarith [Nat.zero_le (m * n * K), Nat.zero_le (m * n), Nat.zero_le (m * K), Nat.zero_le (n * K)]

end SigabaNeo.Lattices.PKE.Regev
