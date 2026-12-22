import PE.ExpLUT.Practical.PackedSampler.Sum
import PE.ExpLUT.Practical.PackedSampler.Workers
import PE.ExpLUT.Practical.PackedSampler.Eliminate
import PE.ExpLUT.Practical.PackedSampler.Trap

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def window (buf : Buffer) (width base : ℕ) : Buffer := fun i => buf (base*width+i)
def tileBase (s : ℕ) := s/tile*tile

def trapAt (buf : Buffer) (s i k : ℕ) :=
  FastWords.read (window buf (M*K) (tileBase s) (((s%tile)*M+i)*K+k))

def gramEntry (buf : Buffer) (s : ℕ) : Square := fun i j =>
  let gram := serial K c0 (fun k => (trapAt buf s i k).times (trapAt buf s j k).star)
  (if i=j then realC (scales calendarBytes).b else c0).minus
    (gram.scale (scales calendarBytes).alpha)

def initSquare (buf : Buffer) (s : ℕ) (unwritten : Square) : Square :=
  fun i j => if j ≤ i then gramEntry buf s i j else unwritten i j

def start (I : Input calendar) (s : Coeff) :=
  startMatrix (p:=calendar) calendarBytes (trapBuffer 14 I.T) s

variable {ms : Master}

theorem trap_at (h : MasterOf ms I) (s : Coeff) (i : Fin M) (k : Fin K) :
    trapAt (cache ms) s i k = trapLoad (p:=calendar) (trapBuffer 14 I.T) s k i := by
  erw [trapAt,window,show tileBase s*(M*K)+((s.val%tile*M+i.val)*K+k.val) =
    (s.val*M+i.val)*K+k.val by unfold tileBase tile M K;omega,cache_eq h]
  rfl

theorem gram_entry (h : MasterOf ms I) (s : Coeff) (i j : Fin M) :
    gramEntry (cache ms) s i j = start I s i j := by
  simp only [gramEntry,serial_full,trap_at h,Fin.val_inj]
  rfl

theorem init_agrees (h : MasterOf ms I) (s : Coeff) (z : Square) :
    Agrees (initSquare (cache ms) s z) 0 (start I s) := by
  intro i j hj
  simp only [initSquare,zero_add,ite_eq_left (show j.val ≤ i.val from hj)]
  exact gram_entry h s i j

def scaleColumns (x : Square) : Square := fun i k =>
  let d := (x k k).re.sqrt
  if i=k then realC d else (x i k).scale d

def factorBlock (buf : Buffer) (s : ℕ) (z : Square) :=
  scaleColumns (iterate (initSquare buf s z) 0 M)

theorem factor_eq (h : MasterOf ms I) (s : Coeff) (z : Square) (i j : Fin M) (hj : j ≤ i) :
    factorBlock (cache ms) s z i j = factorLoop (start I s) i j := by
  have he := schedule_eq (init_agrees h s z)
  have hm := he i j hj
  have hd := he j j le_rfl
  simp only [zero_add] at hm hd
  erw [factorBlock,scaleColumns,hm,hd,factorLoop]
  simp only [Fin.val_inj];rfl

theorem factor_valid (h : MasterOf ms I) (c : Certificate I) (s : Coeff) (z : Square) :
    (∀ i j : Fin M, j ≤ i → (initSquare (cache ms) s z i j).valid) ∧
    (∀ k<M, GoodPivot (iterate (initSquare (cache ms) s z) 0 k) k M) ∧
    (∀ i j : Fin M, j ≤ i → storeOK (factorBlock (cache ms) s z i j)) := by
  have he := init_agrees h s z
  refine ⟨?_,?_,?_⟩
  · intro i j hj
    have hh := he i j hj
    simp only [zero_add] at hh
    erw [hh,start,start_eq c.config];exact c.finished.initial s i j hj
  · have hh := pivots_ok he (c.elimination s)
    simp only [zero_add] at hh;exact hh
  · intro i j hj;rw [factor_eq h s z i j hj];exact c.packedLower s i j hj

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
