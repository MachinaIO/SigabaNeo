import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Refinement

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! Select the last proposal before running the online correction. Thus a
retry chain contains one copy of each attempt and just one online phase. -/

variable {C : Context} {r : C.Input} {s : Shape} {n w used count : ℕ}
abbrev Last (s : Shape) (C : Context) := Word C (32+(64+width s))

def AtEnd (s : Shape) (coins : Stream) (target : Result s.outBytes)
    (y : BitVec (32+(64+width s))) :=
  ∃ (i c : ℕ) (b : BitVec (width s)),
    y = BitVec.ofNat 32 i ++ (BitVec.ofNat 64 c ++ b) ∧
    target = (Sampler.complete s coins i c (read s b)).value (device s)

/-- The number of attempts is positive. The recursion parameter counts
further attempts after the one at the current public tape offset. -/
def attempts (h : s.Valid) : ℕ → {C : Context} → ℕ → Word C w → Ram C → U64 C → Last s C
  | 0,_,i,t,x,c => (Word.constant 32 (i+1)).cat (attempt h i t x c)
  | n+1,_,i,t,x,c =>
    t.share (attempt h i t x c) fun u y ↦
      let a := bank s y
      Word.choose ((status s a).eq (lit 4))
        (attempts h n (i+1) u (memory s a) (counter s y))
        ((Word.constant 32 (i+1)).cat y)

def target (s : Shape) (coins : Stream) (n used count : ℕ) (B : Bank) :=
  (Sampler.attempts s coins (n+1) used count B).value (device s)

theorem stop {t : Word C w} {x : Ram C} {c : U64 C} (h : s.Valid)
    (hc : c.bits r = BitVec.ofNat 64 count) (used n : ℕ) :
    ∃ (v : ℕ) (b : BitVec (width s)),
      (attempt h used t x c).bits r = BitVec.ofNat 64 v ++ b ∧
      target s (Driver.bytes (t.bits r)) n used count (x.read r) =
        (if Sampler.status s (read s b) = 4 then
          Sampler.attempts s (Driver.bytes (t.bits r)) n (used+1) v (read s b)
        else Sampler.complete s (Driver.bytes (t.bits r)) (used+1) v (read s b)).value (device s) := by
  obtain ⟨v,b,hb,g⟩ := attempt_eq h used t x hc
  refine ⟨v,b,hb,?_⟩
  rw [target,Sampler.attempts,Sampler.value]
  exact g (fun a D ↦ if Sampler.status s D = 4 then
    Sampler.attempts s (Driver.bytes (t.bits r)) n (used+1) a D
    else Sampler.complete s (Driver.bytes (t.bits r)) (used+1) a D)

theorem attempts_eq (h : s.Valid) (t : Word C w) (x : Ram C) {c : U64 C}
    (hc : c.bits r = BitVec.ofNat 64 count) (used n : ℕ) :
    AtEnd s (Driver.bytes (t.bits r))
      (target s (Driver.bytes (t.bits r)) n used count (x.read r))
      ((attempts h n used t x c).bits r) := by
  induction n generalizing C used count with
  | zero =>
    obtain ⟨v,b,hb,g⟩ := stop (t:=t) (x:=x) h hc used 0
    refine ⟨used+1,v,b,?_,?_⟩
    · rw [attempts,Word.bits_cat,Word.bits_constant,hb]
    · rw [g,Sampler.attempts,ite_self]
  | succ n ih =>
    obtain ⟨v,b,hb,g⟩ := stop (t:=t) (x:=x) h hc used (n+1)
    rw [attempts]
    apply shared _ _ _ _ (AtEnd s _ _)
    intro D d u y hu hy
    rw [hb] at hy
    obtain ⟨l,m⟩ := Word.split_bits (m:=64) (n:=width s) hy
    have by' : (bank s y).bits d = b := m
    rw [Word.bits_choose,NatWire.test_eq,status_eq,by',read_lit,g]
    by_cases req : Sampler.status s (read s b) = 4
    · rw [ite_eq_left (decide_eq_true req),ite_eq_left req]
      have recRun := ih u (memory s (bank s y)) (c:=counter s y) l (used+1)
      rw [hu,memory,Store.read_wires,by'] at recRun
      exact recRun
    · rw [ite_eq_right req,ite_eq_right (by simp [req])]
      exact ⟨used+1,v,b,by rw [Word.bits_cat,Word.bits_constant,hy],rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
