import PE.ExpLUT.Practical.Reliability.CalendarProvider
import PE.ExpLUT.Practical.Reliability.CalendarScalar

/-! Use one provider for all requests. Each legal read recovers the word at its original address even across different gathers. -/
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

def snapshot (b : Bank) (ids : Ids) (r : ℕ) : Buffers r where
  s i := b .setup (ids .setup) i.val
  k i := b .key (ids .key) i.val
  e i := b .enc (ids .enc) i.val

variable {r : ℕ} {p : Provider} {b : Bank} {ids : Ids} {s : Domain}

def stage (z : Buffers r) : Domain → List Packet
  | .setup => List.ofFn z.s
  | .key => List.ofFn z.k
  | .enc => List.ofFn z.e

theorem stage_length (z : Buffers r) (s : Domain) :
    (stage z s).length = limit r s := by
  cases s <;> simp only [stage,limit,List.length_ofFn]

theorem stage_word (b : Bank) (ids : Ids) {i : ℕ} (hi : i < limit r s) :
    Lookup.fetch (stage (snapshot b ids r) s) i = decode (b s (ids s) i) := by
  have hj : i < (stage (snapshot b ids r) s).length := by rw [stage_length];exact hi
  rw [Lookup.fetch,List.getElem?_eq_getElem hj,Option.getD_some]
  cases s <;> simp only [stage,List.getElem_ofFn,snapshot,decode]

def Realizes (p : Provider) (ids : Ids) (z : Buffers r) :=
  ∀ (s : Domain) (d : Read), d.guard (limit r s) →
    ∃ h, read p r ⟨s,ids s,d⟩ = .ok h ∧
      ∀ i : d.Index, h (ordinal d i) = .ready (Lookup.fetch (stage z s) (d.word i))

theorem realizes (hp : Supplies p b r ids) : Realizes p ids (snapshot b ids r) := by
  intro s d hd
  obtain ⟨h,hr,he⟩ := read_ok hp s hd
  refine ⟨h,hr,fun i => ?_⟩
  rw [stage_word b ids (Read.inside hd i)]
  exact he i

def one (i : ℕ) : Read := ⟨i,1,1,1⟩

theorem one_safe {n i : ℕ} (h : i < n) : (one i).guard n := by
  apply Read.guard_iff.mpr
  simp only [Read.fits,one];omega

theorem single {z : Buffers r} (h : Realizes p ids z)
    {i : ℕ} (hi : i < limit r s) :
    ∃ m, read p r ⟨s,ids s,one i⟩ = .ok m ∧
      m 0 = .ready (Lookup.fetch (stage z s) i) := by
  obtain ⟨m,hm,he⟩ := h s _ (one_safe hi)
  exact ⟨m,hm,he (⟨0,Nat.zero_lt_one⟩,⟨0,Nat.zero_lt_one⟩)⟩

theorem unique {z z' : Buffers r} (h : Realizes p ids z) (h' : Realizes p ids z')
    {i : ℕ} (hi : i < limit r s) :
    Lookup.fetch (stage z s) i = Lookup.fetch (stage z' s) i := by
  obtain ⟨m,hm,he⟩ := single h hi
  obtain ⟨n,hn,hf⟩ := single h' hi
  have hh := Except.ok.inj (hm.symm.trans hn)
  subst n
  exact Cell.ready.inj (he.symm.trans hf)

#print axioms realizes
#print axioms unique
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
