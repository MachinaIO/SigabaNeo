import PE.ExpLUT.Practical.PackedEval.Sparse
import PE.ExpLUT.Practical.PackedEval.Producers

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
namespace Slots

abbrev noise := 32768*384
abbrev narrow := 491520*128
abbrev anchors := 265*30*noise+265*narrow
abbrev message := anchors+4*295*narrow
abbrev init := message+2*narrow
abbrev helper := init+2*60*narrow
abbrev top := helper+2*2700*narrow
abbrev compact := top+2*60*narrow
abbrev setupWords := compact+4*115200*narrow
abbrev errors := 32768*128
abbrev encInit := errors+296*noise
abbrev encHelper := encInit+60*noise
abbrev encTop := encHelper+2700*noise
abbrev encCompact := encTop+120*noise
abbrev encWords := encCompact+115200*noise

def publicHelper (e r j : ℕ) :=
  if e=0 then init+(r*60+j)*narrow
  else helper+((2*rank e+r)*60+j)*narrow
def helperError (e j : ℕ) :=
  if e=0 then encInit+j*noise else encHelper+(rank e*60+j)*noise
def publicCompact (r p k j : ℕ) :=
  compact+2*(r*115200+compIndex p j k)*narrow

def compactError (p k j : ℕ) := encCompact+compIndex p j k*noise

theorem sizes : FinitePE.ub = 128*64 ∧ FinitePE.db = 384*64 ∧
    setupBits calendar = setupWords*64 ∧ encBits calendar = encWords*64 ∧
    setupWords*64 < 2^63 ∧ encWords*64 < 2^63 := by
  rw [setupBits,encBits,helper_count]
  decide +kernel

theorem starts (hr : r<2) (hj : j<60) :
    publicHelper 0 r j + narrow ≤ helper ∧ helperError 0 j + noise ≤ encHelper ∧
    top+(r*60+j)*narrow+narrow ≤ compact ∧
    encTop+(r*60+j)*noise+noise ≤ encCompact := by
  simp only [publicHelper,helperError,ite_true]
  unfold compact encCompact top encTop helper encHelper narrow noise;omega

theorem helper_select (he : e ∈ helperList) (hr : r<2) (hj : j<60) :
    let z := selector e j
    publicHelper e r j = helper+((z/60*2+r)*60+z%60)*narrow ∧
    helperError e j = encHelper+z*noise ∧
    publicHelper e r j+narrow ≤ top ∧ helperError e j+noise ≤ encTop ∧
    (publicHelper e r j-helper)/narrow/60/2=rank e ∧
    (publicHelper e r j-helper)/narrow/60%2=r ∧
    (publicHelper e r j-helper)/narrow%60=j := by
  have h := (rank_ok he).1
  have hn := ((good_helper _).mp he).1.ne'
  simp only [publicHelper,helperError,ite_eq_right hn,selector,top,encTop,narrow,noise]
  refine ⟨?_,trivial,?_,?_,?_,?_,?_⟩ <;> omega

theorem companion_select (hr : r<2) (hp : p<32) (hk : k<60) (hj : j<60) :
    let x := compIndex p j k
    let y := publicCompact r p k j
    let z := compactError p k j
    x < 115200 ∧ y+2*narrow ≤ setupWords ∧ z+noise ≤ encWords ∧
    (y-compact)/(2*narrow)/115200=r ∧ (y-compact)/(2*narrow)%115200=x ∧
    (z-encCompact)/noise=x ∧ x/60/60=p ∧ x/60%60=j ∧ x%60=k := by
  simp only [compIndex,publicCompact,compactError,setupWords,encWords,narrow,noise];omega

theorem anchor_select (hj : j < 295) :
    anchors+2*(295+j)*narrow+2*narrow ≤ message ∧ errors+j*noise+noise ≤ encInit ∧
    message+2*narrow = init ∧ errors+295*noise+noise = encInit := by
  unfold init message encInit narrow noise;omega

theorem rns_coord {wide : Bool} (ha : a + width wide*N*128 ≤ setupWords)
    (ht : t < width wide) (hi : i<N) (hk : k<128) :
    let u := a+(t*N+i)*128+k
    u < setupWords ∧ (u-a)/128/N=t ∧ (u-a)/128%N=i ∧ (u-a)%128=k ∧
    u*64 = a*64+(t*N+i)*FinitePE.ub+k*64 := by
  unfold FinitePE.ub
  cases wide <;> simp only [width,N,Bool.false_eq_true,ite_true,ite_false] at * <;> omega

theorem noise_coord (ha : a+noise ≤ encWords) (hi : i<N) (hk : k<128) (ht : t<3) :
    let u := a+i*384+k*3+t
    u < encWords ∧ (u-a)/384=i ∧ (u-a)%384/3=k ∧ (u-a)%3=t ∧
    u*64 = a*64+i*FinitePE.db+(k*3+t)*64 := by
  rw [sizes.2.1]
  unfold N at hi;unfold noise at ha;omega

theorem branch_shape (hr : r < 2+n) (hc : c=1 ∨ c=16) (hb : b<c)
    (hj : j<60) (ht : t<15) (hi : i<N) :
    let stride := c*60*P
    let z := r*stride+(b*60+j)*P+t*N+i
    z < (2+n)*stride ∧ z/P/60/c=r ∧ z/P/60%c=b ∧ z/P%60=j ∧ z/N%15=t ∧ z%N=i :=
  parent_address hc hb hr hj ht hi

theorem mixed_address (hr : r<2+n) (hj : j<60) (hk : k<60) :
    (r*60+j < (2+n)*60) ∧ (r*60+k)/60=r ∧ (r*60+k)%60=k ∧
    (k/30*60+j < 120) ∧ k/30*30+k%30=k ∧
    (∀ d<60, d≠j → ∀ i, i*60+d ≠ k/30*60+j) := by
  refine ⟨?_,?_,?_,?_,?_,fun d hd he i => ?_⟩ <;> omega

theorem lut_address (hr : r<2+n) (hj : j<60) (hd : d<2) :
    let k := r*2+j/30
    let l := PackedEval.first (j%30)
    k < (2+n)*2 ∧ k*30+j%30 = r*60+j ∧ l+2 ≤ 30 ∧
    k*30+l+d < (2+n)*60 ∧ (k*30+l+d)/60=r ∧
    (k*30+l+d)/30=k ∧ (k*30+l+d)%30=l+d := by
  rw [PackedEval.first_eq (by omega)]
  omega

end Slots

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
