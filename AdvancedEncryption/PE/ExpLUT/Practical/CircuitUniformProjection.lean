import PE.ExpLUT.Practical.CircuitUniformAdvance
/-! The next window is independent of all off-window coefficients.
This is needed when a serialized accumulator is restored on the tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

structure Same (A B : Pair p) : Prop where
  top : ∀ i j, i < rowsN p → j < cols p → A.1 i j = B.1 i j
  low : ∀ j, j < cols p → A.2 j = B.2 j

variable {A B : Pair p}
theorem Same.pack_eq (e : Same A B) : pack A = pack B :=
  Prod.ext (funext fun i => funext fun j => e.top _ _ i.isLt j.isLt)
    (funext fun j => e.low _ j.isLt)
theorem same_pack (A : Pair p) : Same (expandBox (pack A)) A :=
  ⟨fun i j hi hj => by simp [expandBox,pack,hi,hj],
    fun j hj => by simp [expandBox,pack,hj]⟩

theorem Same.mul (e : Same A B) (K : PK p) (C : CT p) (a : ℕ) :
    Same (multiply K C a A) (multiply K C a B) := by
  have right (x : Mat p) (r : ℕ) (d : Fin p.tau) :
      product p x A.1 r (p.tau+d.val) = product p x B.1 r (p.tau+d.val) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [e.top _ _ (row i) (hi d)]
  constructor
  · intro i j l _
    simp only [multiply,mulPK,right]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [e.top _ _ l (lo d)]
  · intro j _
    simp only [multiply,right]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [e.low _ (lo d),e.low _ (hi d)]

theorem Same.routeEq (e : Same A B) (K : PK p) (C : CT p) (x : ℕ) :
    Same (route K C A x) (route K C B x) := by
  unfold route
  generalize List.range p.r = l
  induction l generalizing A B with
  | nil => exact e
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    dsimp only
    split
    · exact e
    · let d := x / p.B^i % p.B
      let k := group p (d*p.B^i)
      let a := p.ell + i*(p.B-1) + (d-1)
      let U := fun T : Pair p => (fun r j => autCoeffs p.n k (T.1 r j),
        fun j => autCoeffs p.n k (T.2 j))
      have f : Same (U A) (U B) :=
        ⟨fun r j hr hj => by simp only [U,e.top _ _ hr hj],
          fun j hj => by simp only [U,e.low _ hj]⟩
      have t := f.mul K C a
      have g (M : Mat p) (r j : ℕ) (hj : j < cols p) :
          product p M (multiply K C a (U A)).1 r j =
            product p M (multiply K C a (U B)).1 r j := by
        apply Finset.sum_congr rfl
        intro y _
        rw [t.top _ _ (row y) hj]
      exact ⟨fun r j _ hj => g _ r j hj,
        fun j hj => congrArg₂ (· + ·) (t.low _ hj) (g _ _ _ hj)⟩

theorem Same.advanceEq (e : Same A B) (K : PK p) (C : CT p) (w : Row p) (b : Bool) :
    Same (advance K C w b A) (advance K C w b B) := by
  have t (i : ℕ) := (e.mul K C w.1).routeEq K C i
  constructor
  · intro r j hr _
    simp only [advance,mix,product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rw [(t i).top _ _ hr (col d)]
  · intro j _
    simp only [advance,mix,product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rw [(t i).low _ (col d)]

end ExpLUTSaved.Uniform.Depth
