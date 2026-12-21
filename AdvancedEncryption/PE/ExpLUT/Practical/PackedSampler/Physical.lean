import PE.ExpLUT.Practical.PackedSampler.Master
import PE.ExpLUT.Practical.PackedSampler.Column
import PE.ExpLUT.Practical.PackedSampler.Read
import PE.ExpLUT.Practical.PackedSampler.Cases

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (master actual)
variable {ms : Master} {a : Active} {x : RowC} {f : Factors} {w : List Bool}

theorem fresh (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000) :
    initOK calendarBytes ∧ initPass q0 (Q.int (2^48)) weightWords ∧
    (∀ i<2*N, (tableC N 14 i).valid) ∧
    (∀ b<63, Clear fun idx : Fin (height (b*128)*N) =>
      (forwardTrap ms (b*128) idx).valid ∧ storeOK (forwardTrap ms (b*128) idx)) ∧
    (∀ b<128, ∀ z, Clear (pivotOK ms (b*tile) z) ∧ Clear (packOK ms (b*tile) z)) := by
  have hc := calendar_checked_words I ha
  exact ⟨hc.finished.init,hc.white.success,hc.roots,
    fun b _ => checked_trap h hc (b*128),fun _ hb => checked_factor h hc hb⟩

theorem engine_column (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (hl : l<c) (hal : a l=true) (rp : ℕ) (x : RowC) (D : Tables calendar) :
    packedColumn ms rp a c l x I D = rawColumn 14 I calendarProfile D :=
  (column_eq h hl hal rp x D).trans (flat_column (calendar_checked_words I ha) D)

theorem read_equal {α : Type} {v u : FiniteSampler.Draw α} (he : v=u)
    (t : List Bool) : v.read t = u.read t := congrArg (fun a => a.read t) he

theorem tape_column (h : master f w=some I.T) (ha : Admitted calendarProfile I.T 21000)
    (hl : l<c) (hal : a l=true) (rp : ℕ) (x : RowC) (bits : List Bool) :
    (packedColumn (decoded f w) rp a c l x I (loadedTables calendar_geometry)).read bits =
    (rawColumn 14 I calendarProfile actual).read bits := by
  apply read_equal
  have ht : loadedTables calendar_geometry=PackedRing.actual := loaded_tables calendar_geometry
  exact (engine_column (actual_master h) ha hl hal rp x _).trans
    (congrArg (rawColumn 14 I calendarProfile) ht)

theorem lane_rounding (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (hl : l<c) (hal : a l=true) (rp : ℕ) {z : Noise} (hx : Holds x l (whiteRows z))
    (idx : Fin (W*N)) (hit : Bool) :
    roundStatus (launchCenters ms rp a c x (l*W*N+idx.val)).re hit =
      if hit then 0 else 1 := by
  obtain ⟨u,hu⟩ := coord_surj idx.isLt
  have hc := checked_lane h (calendar_checked_words I ha) hl hal hx rp
  have he := (hc.2.2.2 u).2.2
  have heq : (SpectralSampler.index u.1 u.2).val = idx.val := (index_eq u.1 u.2).trans hu
  rw [← heq];exact round_status he hit

theorem batch_position (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (n : ℕ) (_hr : r<256) (hal : a (r%8)=true) (rp : ℕ) (x y : RowC) :
    packedColumn ms rp a 8 (r%8) x I actual =
      packedColumn ms rp (fun _ => true) 1 0 y I actual ∧
    columnBase n (r/8*8+r%8) 0=columnBase n r 0 := by
  rw [engine_column h ha (Nat.mod_lt _ (by decide)) hal,
      engine_column h ha (by decide) rfl,Nat.div_add_mod'];exact ⟨rfl,rfl⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
