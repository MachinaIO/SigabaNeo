import PE.ExpLUT.Practical.Reliability.CalendarFixtureSpan

/-! All active test-generator threads and their logical positions, including padded CTAs and the last partial launch. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

namespace Grid
/-- The test generator covers a long scalar interval with consecutive
launches. Each launch uses up to 2^21 CTAs of 128 threads. -/
def chunk := 268435456
def amount (n k : ℕ) := min chunk (n-k*chunk)
def count (n k : ℕ) := (amount n k+127)/128

structure Site (n : ℕ) where
  k : ℕ
  block : ℕ
  tid : ℕ
  existsLaunch : k*chunk < n
  existsBlock : block < count n k
  existsThread : tid < 128

variable {n : ℕ}
def lane (a : Site n) := a.block*128+a.tid
def active (a : Site n) := lane a < amount n a.k
abbrev Worker (n : ℕ) := {a : Site n // active a}

theorem launches {k : ℕ} (h : k*chunk < n) :
    0 < count n k ∧ count n k ≤ 2^21 ∧ (k+1)*chunk = k*chunk+chunk := by
  unfold count amount chunk at *
  omega

theorem word_sizes (h : n*8 < 2^64) (a : Site n) :
    count n a.k < 2^31 ∧ a.block < 2^32 ∧ a.tid < 2^32 ∧
    lane a < 2^28 ∧ a.k*chunk+lane a < 2^64 ∧ (a.k+1)*chunk < 2^64 := by
  have hk := a.existsLaunch
  have hs := a.existsBlock
  have ht := a.existsThread
  have hl := launches hk
  unfold lane chunk at *
  omega

theorem native (h : n*8 < 2^64) (a : Site n) :
    (UInt32.ofNat (count n a.k)).toNat = count n a.k ∧
    ((UInt64.ofNat (a.k*chunk))+(UInt64.ofNat (UInt32.ofNat a.block).toNat*128+
      UInt64.ofNat (UInt32.ofNat a.tid).toNat)).toNat = a.k*chunk+lane a := by
  obtain ⟨hc,hb,ht,hm,hi,_⟩ := word_sizes h a
  refine ⟨UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega),?_⟩
  rw [UInt32.toNat_ofNat_of_lt' hb,UInt32.toNat_ofNat_of_lt' ht]
  have xb : (UInt64.ofNat a.block).toNat = a.block := UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
  have xt : (UInt64.ofNat a.tid).toNat = a.tid := UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
  have xk : (UInt64.ofNat (a.k*chunk)).toNat = a.k*chunk := UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
  unfold lane at *
  rw [uplus _ _ _,uplus _ _ _,utimes _ _ _] <;>
    simp only [UInt64.toNat_add,UInt64.toNat_mul,xb,xt,xk,
      show (128 : UInt64).toNat=128 from rfl] <;> omega

def worker (i : Fin n) : Worker n := by
  let k := i.val/chunk
  let b := i.val%chunk/128
  let t := i.val%128
  have hk : k*chunk<n := by unfold k chunk;omega
  have hb : b<count n k := by unfold count amount k b chunk;omega
  have ht : t<128 := Nat.mod_lt _ (by decide)
  refine ⟨⟨k,b,t,hk,hb,ht⟩,?_⟩
  change b*128+t < amount n k
  unfold amount b k t chunk;omega

def job (w : Worker n) : Fin n :=
  ⟨w.val.k*chunk+lane w.val,by
    have ha := w.property
    have hk := w.val.existsLaunch
    unfold active amount at ha
    omega⟩

theorem address (i : Fin n) : job (worker i) = i := by
  apply Fin.ext
  change i.val/chunk*chunk+(i.val%chunk/128*128+i.val%128)=i.val
  unfold chunk
  omega

theorem unique (w : Worker n) : worker (job w) = w := by
  rcases w with ⟨⟨k,b,t,hk,hb,ht⟩,hw⟩
  apply Subtype.ext
  change b*128+t < amount n k at hw
  have ha : b*128+t<chunk := lt_of_lt_of_le hw (min_le_left _ _)
  have a : (k*chunk+(b*128+t))/chunk = k := by unfold chunk at *;omega
  have u : (k*chunk+(b*128+t))%chunk/128 = b := by unfold chunk at *;omega
  have v : (k*chunk+(b*128+t))%128 = t := by unfold chunk at *;omega
  simp only [job,worker,lane,a,u,v]

def tasks (n : ℕ) : Worker n ≃ Fin n := ⟨job,worker,unique,address⟩

#print axioms native
#print axioms tasks
end Grid

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
