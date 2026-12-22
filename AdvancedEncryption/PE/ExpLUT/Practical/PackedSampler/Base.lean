import PE.ExpLUT.Practical.FastWordChecks
import PE.ExpLUT.Practical.FastWords.Lanes

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

abbrev N := 32768
abbrev M := 265
abbrev K := 30
abbrev W := 295
abbrev L := 15
abbrev tile := 256
abbrev triangle := 35245
abbrev RowId := SpectralSampler.Row calendar
abbrev Noise := Seeds calendarProfile
abbrev Coeff := Fin N
abbrev Certificate (I : Input calendar) := FullCheck 14 calendarBytes I calendarProfile
abbrev Wid := Fin W

def rowId (r : RowId) : ℕ := (finSumFinEquiv r).val
theorem row_lt (r : RowId) : rowId r < W := (finSumFinEquiv r).isLt
theorem index_eq (r : RowId) (i : Coeff) :
    (SpectralSampler.index r i).val = rowId r*N+i.val := by
  change i.val+N*rowId r = _
  rw [Nat.mul_comm,Nat.add_comm]

def gid (b t : ℕ) := b*128+t
def blocks (n : ℕ) := (n+127)/128

theorem launch (hn : 0<n) (hu : n≤2^31) :
    0 < blocks n ∧ blocks n < 2^31 ∧
    (∀ i<n, gid (i/128) (i%128) = i ∧ i/128 < blocks n ∧ i%128<128) ∧
    (∀ b<blocks n, ∀ t<128, gid b t<2^32 ∧ gid b t/128=b ∧ gid b t%128=t) := by
  unfold blocks gid;refine ⟨by omega,by omega,?_,?_⟩ <;> intros <;> omega

theorem direct_grid (hr : 0<r) (hu : r≤8*W) :
    r*N/128*128=r*N ∧ r*N/256*128=r*N/2 ∧
    r*N/128=blocks (r*N) ∧ r*N/256=blocks (r*N/2) ∧
    0<r*N/2 ∧ r*N<2^31 := by unfold W at hu;unfold N blocks;omega

/-- Every failed thread writes the same 1 with atomicExch. Successful
threads leave the flag unchanged. The order can have repeated events. -/
def sticky {α : Type} (ok : α → Prop) (bad : Bool) (order : List α) := by
  classical
  exact order.foldl (fun z a => if ok a then z else true) bad

theorem sticky_clean {α : Type} (ok : α → Prop) (bad : Bool) (order : List α) :
    sticky ok bad order = false ↔ bad=false ∧ ∀ a ∈ order, ok a := by
  classical
  induction order generalizing bad with
  | nil => simp [sticky]
  | cons a l ih =>
    change sticky ok (if ok a then bad else true) l = false ↔ _
    rw [ih];by_cases h : ok a <;> simp [h]

theorem sticky_success {α : Type} {ok : α → Prop} (h : ∀ a, ok a) (order : List α) :
    sticky ok false order=false := (sticky_clean ..).2 ⟨rfl,fun a _ => h a⟩

theorem sticky_deterministic {α : Type} (ok : α → Prop) (bad : Bool) {xs ys : List α}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    sticky ok bad xs = sticky ok bad ys := by
  have e : sticky ok bad xs = false ↔ sticky ok bad ys = false := by
    rw [sticky_clean,sticky_clean];simp only [h]
  cases hx : sticky ok bad xs <;> cases hy : sticky ok bad ys <;> simp_all

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
