import PE.ExpLUT.Practical.PackedSampler.Engine

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

theorem row_surj (hr : r<W) : ∃ u : RowId, rowId u = r := by
  by_cases hh : r<M
  · exact ⟨.inl ⟨r,hh⟩,rfl⟩
  · refine ⟨.inr ⟨r-M,by change r-M<K;unfold K M W at *;omega⟩,?_⟩
    change M+(r-M)=r;omega

theorem coord_surj (hi : i<W*N) :
    ∃ u : Coordinate calendar, rowId u.1*N+u.2.val=i := by
  obtain ⟨u,hu⟩ := row_surj (r:=i/N) (by unfold W N at *;omega)
  refine ⟨(u,⟨i%N,Nat.mod_lt _ (by decide)⟩),?_⟩
  change rowId u*N+i%N=i
  rw [hu,Nat.div_add_mod']

variable {ms : Master} {resident : ℕ} {x : RowC} {z : Noise} {a : Active}

theorem checked_apply (h : MasterOf ms I) (hc : Certificate I) (hl : l<c) (ha : a l=true)
    (hx : Holds x l (whiteRows z)) (hb : b<128) (resident : ℕ) (idx : Fin (tile*W)) :
    (resultTile ms resident (runTiles ms resident a c (transformActive false a c x) b)
      l (b*tile) idx).valid := by
  have hi := idx.isLt
  obtain ⟨r,hr⟩ := row_surj (Nat.mod_lt idx.val (by decide : 0<W))
  let s : Coeff := ⟨b*tile+idx.val/W,by unfold N tile W at *;omega⟩
  have hs : s.val/tile=b := by dsimp [s];unfold tile W at *;omega
  have he : Slot (runTiles ms resident a c (transformActive false a c x) b)
      l (seedInput 14 calendarProfile z) s := by
    intro u
    rw [progress h hl ha (seed_fft hx hl ha),hs,ite_eq_right (by omega)]
  rw [resultTile,← hr]
  erw [apply_eq h resident s he r]
  exact hc.slots z r s

theorem masked (hl : l<c) (ha : a l=false) (hi : i<W*N) :
    launchCenters ms resident a c x (l*W*N+i) = x (l*W*N+i) := by
  have hd : (l*W*N+i)/(W*N)=l := by unfold W N at *;omega
  have hu (n : ℕ) (y : RowC) : runTiles ms resident a c y n (l*W*N+i)=y (l*W*N+i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show runTiles ms resident a c y (n+1) =
        runTile ms resident a c (runTiles ms resident a c y n) n by
          rw [runTiles,List.range_succ,List.foldl_append];rfl]
      simp only [runTile,hd,hl,ha,Bool.false_eq_true,false_and,true_and,ite_false,ih]
  have ht (inv : Bool) (y : RowC) : transformActive inv a c y (l*W*N+i)=y (l*W*N+i) := by
    simp only [transformActive,hd,ha,Bool.false_eq_true,ite_false]
  rw [launchCenters];rw [ht,hu,ht]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
