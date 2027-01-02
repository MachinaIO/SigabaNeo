import SigabaNeoStd.Probability.Coins
import SigabaNeoStd.Encode.ListIndex
import SigabaNeoStd.Encode.Positions

/-! # Sampling independent families in an explicit order -/

namespace SigabaNeo.CoinBlocks

open Cslib Cslib.Probability SigabaNeo.Encode

/-- The block of `n` coins at the offset `off`. -/
def slice (cs : List Bool) (off n : ℕ) : List Bool := (cs.drop off).take n

/-- A family read from consecutive blocks of `k` coins, in the order of the list `l`. -/
def famOf {ι α : Type} [DecidableEq ι] (l : List ι) (k : ℕ) (g : List Bool → α)
    (cs : List Bool) : ι → α :=
  fun i => g (slice cs (l.idxOf i * k) k)

theorem slice_eq_block (cs : List Bool) (j k : ℕ) (h : j * k + k ≤ cs.length) :
    slice cs (j * k) k = block k cs j := by
  unfold slice block
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, bit]
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mul_comm]; omega)]
    simp only [Option.getD_some]
    congr 1
    ring

theorem slice_take (cs : List Bool) {o r n : ℕ} (h : o + r ≤ n) :
    slice (cs.take n) o r = slice cs o r := by
  unfold slice
  rw [List.drop_take, List.take_take]
  congr 1
  omega

variable {ι α : Type} [DecidableEq ι]

theorem famOf_take {l : List ι} (hl : ∀ i, i ∈ l) {k n : ℕ} (hn : l.length * k ≤ n)
    (g : List Bool → α) (cs : List Bool) : famOf l k g (cs.take n) = famOf l k g cs := by
  funext i
  unfold famOf
  have := List.idxOf_lt_length_of_mem (hl i)
  rw [slice_take]
  have : (l.idxOf i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right _ this
  nlinarith

theorem famOf_take_drop {l : List ι} (hl : ∀ i, i ∈ l) {k off n : ℕ}
    (hn : off + l.length * k ≤ n) (g : List Bool → α) (cs : List Bool) :
    famOf l k g ((cs.take n).drop off) = famOf l k g (cs.drop off) := by
  rw [List.drop_take]
  exact famOf_take hl (by omega) g _

theorem famOf_block {ι α : Type} [DecidableEq ι] {l : List ι} (hl : ∀ i, i ∈ l) {k : ℕ}
    (g : List Bool → α) (cs : List Bool) (hlen : l.length * k ≤ cs.length) (i : ι) {r : ℕ}
    (hr : @List.idxOf ι instBEqOfDecidableEq i l = r) :
    famOf l k g cs i = g (block k (cs.take (l.length * k)) r) := by
  unfold famOf
  have hlt : r < l.length := hr ▸ List.idxOf_lt_length_of_mem (hl i)
  have h1 : r * k + k ≤ l.length * k := by nlinarith
  rw [hr, ← slice_take cs h1, slice_eq_block _ _ _ (by rw [List.length_take]; omega)]

/-- **The blocks of a complete enumeration are independent.** -/
theorem coins_map_famOf [Fintype ι] [Finite α] (l : List ι) (hl : IsEnumeration l) (k : ℕ)
    (g : List Bool → α) :
    (coins (l.length * k)).map (famOf l k g) = PMF.pi fun _ : ι => (coins k).map g := by
  rw [← coins_map_blocksE (@Enum.positions ι ⟨l, hl.1, hl.2⟩ _) k g]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun cs hcs => ?_
  have hlen := BitString.length_of_mem_support_uniformList hcs
  funext i
  unfold famOf
  congr 1
  have := List.idxOf_lt_length_of_mem (hl.2 i)
  refine slice_eq_block cs _ _ ?_
  have : (l.idxOf i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right _ this
  nlinarith

/-- **One more block of coins**: a function of the prefix and a function of the rest. -/
theorem coins_step {β γ : Type} (X a : ℕ) (P : List Bool → β) (Q : List Bool → γ)
    (Q' : List Bool → γ) (hP : ∀ s, P (s.take X) = P s) (hQ : ∀ s, Q s = Q' (s.drop X)) :
    (coins (X + a)).map (fun s => (P s, Q s)) =
      ((coins X).map P).bind fun p => ((coins a).map Q').map fun q => (p, q) := by
  have e : (fun s => (P s, Q s)) = fun s => (fun u v => (P u, Q' v)) (s.take X) (s.drop X) := by
    funext s; dsimp only; rw [hP, hQ]
  refine (congrArg (fun f => PMF.map f (coins (X + a))) e).trans
    ((uniformList_map_split X a fun u v => (P u, Q' v)).trans ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- Reading blocks of `m` coins read bit by bit through an enumeration. -/
theorem coins_map_bits {ι : Type} [Fintype ι] [DecidableEq ι] [bq : BEq ι] [LawfulBEq ι]
    (l : List ι) (hl : IsEnumeration l) (m : ℕ) :
    (coins (l.length * m)).map (fun z (i : ι) (w : Fin m) => z.getD (l.idxOf i * m + w) false) =
      PMF.pi fun _ : ι => PMF.uniformOfFintype (Fin m → Bool) := by
  have h := coins_map_blocksE (@Enum.positions ι ⟨l, hl.1, hl.2⟩ _) m fun z (w : Fin m) => z.getD w false
  have hu : (coins m).map (fun z (w : Fin m) => z.getD w false) =
      PMF.uniformOfFintype (Fin m → Bool) := by
    rw [coins_eq, PMF.map_comp]
    convert PMF.map_id (PMF.uniformOfFintype (Fin m → Bool)) using 2
    funext b w
    simp [List.getD_eq_getElem?_getD]
  rw [hu] at h
  rw [← h]
  congr 1
  funext z i w
  simp only [block, List.getD_eq_getElem?_getD, List.getElem?_ofFn, w.isLt, ↓reduceDIte,
    Option.getD_some, bit]
  show _ = (z[m * @List.idxOf ι instBEqOfDecidableEq i l + ↑w]?).getD false
  rw [idxOf_inst (bq := bq), mul_comm]

end SigabaNeo.CoinBlocks
