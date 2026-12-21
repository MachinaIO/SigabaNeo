import ExpLUT.Limbs

namespace ExpLUT
open Lachesis Lachesis.Front

def lookupBody : Code := kernel% "../ptx/probes.ptx" "lookup"

def rankPoint (n : Nat) (s : S) : Prop :=
  s.pc = 19 ∧ s.regs 16 = some (n/B%B) ∧ s.regs 13 = some (n%B)

def lookupReads (p a u count h l : Nat) :=
  let last := add a ((count-1)*16)
  params [p,a,u] ++ [.read (.sp .global) 4 (address a 3072) count,
    .read (.sp .global) 8 (address last 0) h, .read (.sp .global) 8 (address last 8) l]

private theorem offset (count : Nat) (hc : 0 < count) (hc' : count ≤ 192) :
    AluOp.apply (.mulWide 32 true)
      [AluOp.apply (.add 32) [count,4294967295],16] = (count-1)*16 := by
  have hm : AluOp.apply (.add 32) [count,4294967295] = count-1 := by
    change (count + 4294967295) % 2^32 = count-1
    omega
  rw [hm]
  have h : toInt 32 (count-1) = ((count-1 : Nat) : Int) := by
    unfold toInt
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  change ofInt 64 (toInt 32 (count-1) * toInt 32 16) = _
  rw [h, show toInt 32 16 = 16 from rfl]
  unfold ofInt
  omega

private theorem rank (h l u : Nat) (hh : h < B) (hl : l < B) (hu : u < B) :
    add (hi h u) (carry (hi l u) (lo h u)) = mag h l * u / B / B % B ∧
    add (hi l u) (lo h u) = mag h l * u / B % B := by
  have hs : mag h l * u = h*u*B + l*u := by unfold mag; ring
  have ht : hi l u < B := by
    rw [high hl hu]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hl hu)
  have ht' : lo h u < B := Nat.mod_lt _ (by decide : 0 < B)
  have hc := carry_eq ht ht'
  rw [hs, hc, high hh hu, high hl hu]
  simp only [add, lo, AluOp.apply, B]
  constructor <;> omega

/-- The actual binary-search kernel, stopped after its rank calculation. -/
theorem lookup_rank (p a u count h l : Nat) (hc : 0 < count) (hc' : count ≤ 192)
    (hh : h < B) (hl : l < B) (hu : u < B)
    (e : E) (hb : e.code = lookupBody) (he : e.entry = 0)
    (ok : ∀ x ∈ lookupReads p a u count h l, Access.backed e x) :
    Path e (rankPoint (mag h l * u / B)) e.start (lookupReads p a u count h l) := by
  refine prefixCert ?_ hb he ok
  unfold lookupReads
  rw [← offset count hc hc']
  repeat first
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.reached ?_
  have ht := rank h l u hh hl hu
  refine ⟨?_,congrArg some ht.1,congrArg some ht.2⟩
  change e.entry + 19 = 19
  rw [he]

#print axioms lookup_rank
end ExpLUT
