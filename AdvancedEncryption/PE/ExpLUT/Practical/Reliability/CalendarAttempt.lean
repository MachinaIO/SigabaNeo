import PE.ExpLUT.Practical.Reliability.CalendarAccept

/-! All initialized bin and point choices agree with the finite three-word sampler, before retry. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Lookup
open IntegerTable

variable (A : Parameters)

/-- The outer option distinguishes a failed initializer or access from
a valid rejection. Exactly three reserved words belong to this job. -/
def attempt (u v c : UInt64) : Option (Option ℤ) :=
  (blockWidth A).bind fun w =>
    let n := (physicalCount A w).toNat
    let buf := generate A w
    if n = 0 ∨ n > 192 ∨ (buf n).value = 0 then none else
      (loop n buf ((buf n).rank u) 8 0 n).bind fun k =>
        if k < n then some (decidePoint A w buf k v c) else none

/-- Relate the signed index in the mathematical specification to the
nonnegative physical index used to address the cumulative buffer. -/
theorem position_eq {i : ℤ} (hi : 0 ≤ i) (v : UInt64) :
    point A i.toNat (i.toNat/2*2^shift A + v.toNat%2^shift A) =
    let off := i/2 * (↑(2^shift A:ℕ):ℤ) + (v.toNat % 2^shift A : ℕ)
    if i%2 = 0 then A.center/unit-off else A.center/unit+1+off := by
  simp only [point,base_eq,Nat.cast_add,Nat.cast_mul,
    show (↑(i.toNat/2:ℕ):ℤ) = i/2 by omega,show i.toNat%2 = 0 ↔ i%2 = 0 by omega]
  split <;> ring

theorem attempt_eq (h : Sized A) (a : Valid A) (u v c : UInt64) :
    attempt A u v c =
      some (CDT.Block.attempt (table A a).bins 64 (word u,word v,word c)) := by
  let k := (weights A a).findBin 64 (word u)
  obtain ⟨he,hj,hk⟩ := search A a u
  have hn := capacity A
  have hp := nonempty A a
  have ok : ¬(count A = 0 ∨ count A > 192 ∨ (scan A (count A)).value = 0) := by omega
  have hs : loop (count A) (generate A (width A)) ((scan A (count A)).rank u) 8 0 (count A) =
      some k.toNat := by
    rw [loop_congr (count A) (fun i hi => generate_eq A h hi)]
    exact he
  simp only [attempt,width_eq A h,Option.bind_some,count_eq A h,generate_eq A h le_rfl,ok,
    ↓reduceIte]
  rw [hs,Option.bind_some,ite_eq_left (show k.toNat < count A from hk)]
  unfold k
  rw [decision A h a hk,position_eq A hj,Int.toNat_of_nonneg hj]
  rfl

theorem reader (h : Sized A) (a : Valid A) (u v c : Packet) :
    attempt A (assemble (List.ofFn u)) (assemble (List.ofFn v)) (assemble (List.ofFn c)) =
      some ((FiniteSampler.one (table A a)).read (tape [u,v,c])) := by
  rw [attempt_eq A h a,draw]
  rfl

#print axioms reader
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
