import PE.ExpLUT.Practical.Reliability.CalendarBytes
import PE.ExpLUT.Practical.Reliability.CalendarSession

/-! Model Input::read and its transport errors for a provider of immutable bytes keyed by stage and invocation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 3200
inductive Domain where
  | setup
  | key
  | enc
  deriving DecidableEq

def limit (r : ℕ) : Domain → ℕ
  | .setup => setupWords
  | .key => keyWords r
  | .enc => encWords

theorem fits64 {r : ℕ} (hr : r ≤ 64) (s : Domain) : limit r s * 8 < 2^64 := by
  obtain ⟨a,b,c⟩ := capacity hr
  cases s
  · exact a
  · exact b
  · exact c

/-- Different calls can share the same store. Invocation numbers are
private and may be different for each of the three domains. -/
abbrev Ids := Domain → UInt64
abbrev Bank := Domain → UInt64 → ℕ → Packet

structure Request where
  stage : Domain
  id : UInt64
  rect : Read

def size (d : Read) := 8*d.width*d.count

/-- The provider is an external capability. It may report a transport
error or throw the sampler's abort exception. Its reported size is in bytes. -/
inductive Reply where
  | returned (written : ℕ) (data : Bytes)
  | error
  | abort

abbrev Provider := Request → Reply

def served (b : Bank) (q : Request) (m : Bytes) :=
  ∀ (i : q.rect.Index) (j : Fin 8),
    m (8*ordinal q.rect i + j.val) = b q.stage q.id (q.rect.word i) j

/-- This interface only constrains accepted addresses of the selected
handles. It specifies bytes, with no assumption on conversion or output. -/
def Supplies (p : Provider) (b : Bank) (r : ℕ) (ids : Ids) : Prop :=
  ∀ (s : Domain) (d : Read), d.guard (limit r s) →
    ∃ m, p ⟨s,ids s,d⟩ = .returned (size d) m ∧ served b ⟨s,ids s,d⟩ m

inductive Fault where
  | range
  | short
  | transport
  | abort
  deriving DecidableEq

def unwrap (r : ℕ) (d : Read) : Reply → Except Fault Heap
  | .error => .error .transport
  | .abort => .error (if r = 1 then .abort else .transport)
  | .returned k m =>
    if k = size d then .ok (inPlace m (d.count*d.width)) else .error .short

instance (d : Read) (n : ℕ) : Decidable (d.guard n) := by
  unfold Read.guard;infer_instance

def read (p : Provider) (r : ℕ) (q : Request) : Except Fault Heap :=
  if q.rect.guard (limit r q.stage) then unwrap r q.rect (p q) else .error .range

variable {p : Provider} {r : ℕ} {q : Request} {b : Bank} {ids : Ids}
theorem outside (h : ¬q.rect.guard (limit r q.stage)) :
    read p r q = .error .range := ite_eq_right h

theorem wrong_size (hg : q.rect.guard (limit r q.stage)) {k : ℕ} {m : Bytes}
    (h : p q = .returned k m) (hk : k ≠ size q.rect) :
    read p r q = .error .short := by
  rw [read,ite_eq_left hg,h,unwrap,ite_eq_right hk]

theorem no_retry (hr : 1 < r) :
    read p r q ≠ .error .abort := by
  rw [read];split
  · cases p q <;> simp only [unwrap,ite_eq_right hr.ne']
    · split <;> simp
    · simp
    · simp
  · simp

/-- The returned heap contains exactly the requested packed native words.
No other callback bytes affect the result. -/
theorem read_ok (hp : Supplies p b r ids) (s : Domain) {d : Read}
    (hg : d.guard (limit r s)) :
    ∃ h, read p r ⟨s,ids s,d⟩ = .ok h ∧
      ∀ i : d.Index, h (ordinal d i) = .ready (decode (b s (ids s) (d.word i))) := by
  obtain ⟨m,hm,hs⟩ := hp s d hg
  refine ⟨inPlace m (d.count*d.width),?_,fun i => ?_⟩
  · simp only [read,hg,ite_true,hm,unwrap]
  · have he : packet m (ordinal d i) = b s (ids s) (d.word i) := funext (hs i)
    rw [current,ite_eq_left (ordinal_bound i),he]

#print axioms wrong_size
#print axioms no_retry
#print axioms read_ok
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
