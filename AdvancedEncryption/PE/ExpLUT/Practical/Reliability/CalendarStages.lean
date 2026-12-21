import PE.ExpLUT.Practical.Reliability.CalendarOrder
import PE.ExpLUT.Practical.Gadget.Paths

/-! Exact alignment of calendar Setup, extension, spectral, GPV and encryption regions. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

-- Units and bases from calendar_tape.cuh. One wide RNS polynomial
-- consumes two narrow slots. A CDT trial consumes three words.
def uniformWords : ℕ := 128
def gaussianWords : ℕ := 3*128
def noise : ℕ := 32768*gaussianWords
def narrowWords : ℕ := 15*32768*uniformWords
def blocks : ℕ := 32*60*60
def left : ℕ := 265*30*noise
def anchors := left+265*narrowWords
def message := anchors+4*295*narrowWords
def init := message+2*narrowWords
def helper := init+2*60*narrowWords
def top := helper+2*(45*60)*narrowWords
def compact := top+2*60*narrowWords
def setupWords := compact+4*blocks*narrowWords

def errors : ℕ := 32768*uniformWords
def encInit := errors+(295+1)*noise
def encHelper := encInit+60*noise
def encTop := encHelper+45*60*noise
def encCompact := encTop+2*60*noise
def encWords := encCompact+blocks*noise

def dcStart := 256*(45*60)*noise
def identity := dcStart+256*30*noise
def output := identity+256*noise

def wideIndex (pkg j k : ℕ) := (pkg*60+j)*60+k

theorem sizes :
    setupWords = 29536938885120 ∧ encWords = 1489518985216 ∧
    output+60*noise = E ∧ (2*295+30)*noise = B ∧
    keyWords 23 = 89924283924480 ∧ keyWords 64 = 171807835422720 := by
  decide +kernel

theorem setup_size : setupBits calendar = setupWords*64 := by
  rw [setupBits,helpers,count]
  rfl

theorem enc_size : encBits calendar = encWords*64 := by
  rw [encBits,ite_eq_right (show calendar.sigmaChi ≠ 0 by norm_num [calendar]),helpers,count]
  rfl

theorem capacity {r : ℕ} (hr : r ≤ 64) :
    setupWords*8 < 2^64 ∧ keyWords r*8 < 2^64 ∧ encWords*8 < 2^64 := by
  refine ⟨by decide,?_,by decide⟩
  unfold keyWords columnEnd B E
  omega

theorem unit_lengths : ub = 64*uniformWords ∧ db = 64*gaussianWords ∧
    calendar.n*db = 64*noise ∧ calendar.qPrimes.length*calendar.n*ub = 64*narrowWords :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Index on the right of the trapdoor block in `FinitePE.setup`. -/
def publicBits (i : ℕ) := calendar.mBar*calendar.tau*calendar.n*db +
  i*(calendar.qPrimes.length*calendar.n*ub)

theorem public_base (i : ℕ) : publicBits i = (left+i*narrowWords)*64 := by
  unfold publicBits
  rw [unit_lengths.2.2.2,show calendar.mBar*calendar.tau*calendar.n*db = left*64 by rfl]
  ring

theorem trap (i j k : ℕ) :
    (i*calendar.tau+j)*calendar.n*db+k*db =
      ((i*30+j)*noise+k*gaussianWords)*64 := by
  rw [Nat.mul_assoc,unit_lengths.2.2.1,unit_lengths.2.1,show calendar.tau = 30 by rfl]
  ring

theorem rns_slot (i limb k : ℕ) :
    publicBits i + (limb*calendar.n+k)*ub =
    (left+i*narrowWords+(limb*32768+k)*uniformWords)*64 := by
  rw [public_base,unit_lengths.1,show calendar.n = 32768 by rfl]
  ring

theorem setup_blocks (r j : ℕ) :
    let a := calendar.mBar+4*calendar.mB
    let b := a+2+2*m calendar
    let c := b+2*helpers calendar
    publicBits (calendar.mBar+2*(r*calendar.mB+j)) =
      (anchors+2*(r*295+j)*narrowWords)*64 ∧
    publicBits (a+j) = (message+j*narrowWords)*64 ∧
    publicBits (a+2+r*m calendar+j) = (init+(r*60+j)*narrowWords)*64 ∧
    publicBits (b+((j/m calendar)*2+r)*m calendar+j%m calendar) =
      (helper+((2*(j/60)+r)*60+j%60)*narrowWords)*64 ∧
    publicBits (c+j) = (top+j*narrowWords)*64 ∧
    publicBits (c+calendar.ell*m calendar+2*(r*companions calendar+j)) =
      (compact+2*(r*blocks+j)*narrowWords)*64 := by
  dsimp only
  simp only [public_base,helpers,count,show calendar.mBar = 265 by rfl,
    show calendar.mB = 295 by rfl,show m calendar = 60 by rfl,
    show calendar.ell = 2 by rfl,show companions calendar = blocks by rfl,
    compact,top,helper,init,message,anchors]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem public_helper (rank r j : ℕ) (hj : j < 60) :
    let i := rank*60+j
    publicBits (calendar.mBar+4*calendar.mB+2+2*m calendar+
      ((i/m calendar)*2+r)*m calendar+i%m calendar) =
      (helper+(2*rank+r)*60*narrowWords+j*narrowWords)*64 := by
  have h := (setup_blocks r (rank*60+j)).2.2.2.1
  dsimp only
  rw [h,show (rank*60+j)/60 = rank by omega,
    show (rank*60+j)%60 = j by omega]
  ring

def encBitsAt (i : ℕ) := calendar.n*ub+i*calendar.n*db

theorem enc_base (i : ℕ) : encBitsAt i = (errors+i*noise)*64 := by
  rw [encBitsAt,show calendar.n*ub = errors*64 by rfl,
    Nat.mul_assoc i,unit_lengths.2.2.1]
  ring

theorem enc_blocks (j : ℕ) :
    let a := calendar.mB+1+m calendar
    encBitsAt (calendar.mB+1+j) = (encInit+j*noise)*64 ∧
    encBitsAt (a+j) = (encHelper+j*noise)*64 ∧
    encBitsAt (a+helpers calendar+j) = (encTop+j*noise)*64 ∧
    encBitsAt (a+helpers calendar+calendar.ell*m calendar+j) =
      (encCompact+j*noise)*64 := by
  dsimp only
  simp only [enc_base,helpers,count,show calendar.mB = 295 by rfl,
    show m calendar = 60 by rfl,show calendar.ell = 2 by rfl,
    encCompact,encTop,encHelper,encInit]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- One compressed column as generated across all 60 rows in a single
tile. This is the additional stride of `Generated<span>`. -/
theorem companion_slice (pkg k j i span : ℕ) (hi : i < span) :
    let lane := j*span+i
    wideIndex pkg 0 k * span + (lane + (lane/span)*(60-1)*span) =
      wideIndex pkg j k * span+i := by
  have hj : (j*span+i)/span = j := by
    rw [Nat.mul_comm j,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]
  dsimp only
  rw [hj]
  unfold wideIndex
  ring

/-- All four extension regions, before adding the independent candidate
interval. Coordinates are polynomials, with one reservation per coefficient. -/
theorem extension_blocks (i r j : ℕ) :
    let h := calendar.helperIndices.length
    let a := calendar.W*h*m calendar
    let b := a+calendar.W*calendar.mc*calendar.tau
    let c := b+calendar.W
    ((i*h+r)*m calendar+j)*noise = (i*45+r)*60*noise+j*noise ∧
    (a+i*calendar.tau+j)*noise = dcStart+(i*30+j)*noise ∧
    (b+i)*noise = identity+i*noise ∧
    (c+j)*noise = output+j*noise := by
  dsimp only
  simp only [count,show calendar.W = 256 by rfl,show calendar.mc = 1 by rfl,
    show calendar.tau = 30 by rfl,show m calendar = 60 by rfl,
    output,identity,dcStart]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem extension_attempt (c r i j trial word : ℕ) :
    Extension.offset (Extension.slots calendar) (ColumnRetry.region calendar r)
      (i*calendar.n+j) c + 192*trial + 64*word =
    (candidateStart c r+i*noise+j*gaussianWords+trial*3+word)*64 := by
  rw [at_extension,show calendar.n = 32768 by rfl]
  unfold noise gaussianWords
  ring

theorem spectral_order (a : SpectralSampler.Row calendar) (j : Fin calendar.n) :
    (SpectralSampler.index a j).val = (finSumFinEquiv a).val*32768+j.val ∧
    (FiniteSampler.coordinateOrder calendar (a,j)).val =
      (finSumFinEquiv a).val*32768+j.val := by
  change j.val+32768*(finSumFinEquiv a).val = _ ∧ j.val+32768*(finSumFinEquiv a).val = _
  constructor <;> ring

/-- In a two-place limb, event zero lifts the residue and event one
chooses the high digit. The two retry counters are separate. -/
theorem gpv_order (i : Tower calendar) (j : Fin calendar.n) (t : Place calendar) :
    (Gadget.order calendar (i,j,t)).val = (i.val*32768+j.val)*2+t.val := by
  have ht : Gadget.reverseHigh t = t := by
    exact (show ∀ u : Fin 2, Gadget.reverseHigh u = u by decide +kernel) t
  change (Gadget.reverseHigh t).val+2*j.val+(32768*2)*i.val = _
  rw [ht]
  ring

theorem gpv_event (i : Tower calendar) (j : Fin calendar.n) (t : Place calendar) :
    (GPV.schedule calendar)[(i.val*32768+j.val)*2+t.val]? = some (i,j,t) := by
  rw [Gadget.schedule_eq,← gpv_order,List.getElem?_ofFn,dite_eq_left (Fin.isLt _)]
  exact congrArg some ((Gadget.order calendar).symm_apply_apply _)

theorem column_offsets (r row t j : ℕ) :
    let start := ColumnRetry.start calendar r row t
    let n := calendar.mB*calendar.n
    let b := columnBase r row t
    start+j*db = (b+j*gaussianWords)*64 ∧
    start+n*db+j*db = (b+295*noise+j*gaussianWords)*64 ∧
    start+2*n*db+j*db = (b+2*295*noise+j*gaussianWords)*64 := by
  dsimp only
  rw [at_column,show calendar.mB = 295 by rfl,show calendar.n = 32768 by rfl,
    unit_lengths.2.1]
  unfold noise
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms indices
#print axioms setup_blocks
#print axioms enc_blocks
#print axioms extension_attempt
#print axioms gpv_event
#print axioms column_offsets

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
