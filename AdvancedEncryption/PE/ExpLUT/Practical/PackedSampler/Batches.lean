import PE.ExpLUT.Practical.PackedSampler.Butterfly

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

abbrev Sample := RowId → Coeff → C
abbrev Active := ℕ → Bool
def atCell (lane row j : ℕ) := lane*W*N+row*N+j
def Holds (v : RowC) (lane : ℕ) (f : Sample) :=
  ∀ r j, v (atCell lane (rowId r) j.val) = f r j

theorem cell_address (hl : l<c) (hr : r<W) (hj : j<N) :
    let a := atCell l r j
    a<c*W*N ∧ a/(W*N)=l ∧ a%(W*N)=r*N+j ∧ a/N%W=r ∧ a%N=j ∧
    a=(l*W+r)*N+j := by
  simp only [atCell,W,N] at *;omega

theorem distinct (ha : a<W) (hb : b<W) (hi : i<N) (hj : j<N)
    (he : atCell l a i = atCell t b j) :
    l=t ∧ a=b ∧ i=j := by
  unfold atCell at he;unfold N W at *;omega

def whiteWord (z : ℤ) := realC ((integer z).times (fraction (limb (2^16))))
def whiteRows (x : Noise) : Sample := fun r j =>
  whiteWord (x (SpectralSampler.index r j)).valMinAbs

def whiteBuffer (xs : ℕ → Noise) : RowC := fun i =>
  let a := i%(W*N)
  whiteWord (xs (i/(W*N)) ⟨a, Nat.mod_lt _ (by decide : 0<W*N)⟩).valMinAbs

theorem white_at (xs : ℕ → Noise) (l : ℕ) : Holds (whiteBuffer xs) l (whiteRows (xs l)) := by
  intro r j
  have ha := cell_address (Nat.lt_succ_self l) (row_lt r) j.isLt
  have he : (⟨atCell l (rowId r) j.val%(W*N),Nat.mod_lt _ (by decide : 0<W*N)⟩ :
      Fin (calendar.mB*calendar.n)) = SpectralSampler.index r j :=
    Fin.ext (ha.2.2.1.trans (index_eq r j).symm)
  simp only [whiteBuffer,ha.2.1,whiteRows,he]

def allLive (a : Active) (c : ℕ) := ∀ l<c, a l=true
def transformActive (inv : Bool) (a : Active) (c : ℕ) (x : RowC) : RowC := by
  classical
  exact fun i =>
    let l := i/(W*N)
    if a l then
      if allLive a c then fft inv x i else
        fft inv (fun j => x (l*W*N+j)) (i%(W*N))
    else x i

theorem transform_at {x : RowC} {f : Sample} {a : Active} (inv : Bool)
    (hl : l<c) (ha : a l=true) (hx : Holds x l f) :
    Holds (transformActive inv a c x) l (fun r => sequential 14 inv (f r)) := by
  intro r j
  obtain ⟨_,hd,hm,_,_,he⟩ := cell_address hl (row_lt r) j.isLt
  simp only [transformActive,hd,ha,ite_true,hm]
  split
  · rw [he]
    exact fft_eq _ _ _ _ (fun i => by
      rw [← (cell_address hl (row_lt r) i.isLt).2.2.2.2.2];exact hx _ _) _
  · apply fft_eq;intro i;rw [← Nat.add_assoc];exact hx _ _

theorem masked_fft (x : RowC) {a : Active} (inv : Bool) (hl : l<c) (ha : a l=false)
    (hr : r<W) (hj : j<N) :
    transformActive inv a c x (atCell l r j) = x (atCell l r j) := by
  simp only [transformActive,(cell_address hl hr hj).2.1,ha,Bool.false_eq_true,ite_false]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
