import ExpLUT.Limbs

namespace ExpLUT
open Lachesis Lachesis.Front

def lookupBody : Code := kernel% "../ptx/probes.ptx" "lookup"

def rankPoint (n : Nat) (s : S) : Prop :=
  s.pc = 18 ∧ s.regs 15 = some (n/B%B) ∧ s.regs 12 = some (n%B)

def lookupReads (p a u count h l : Nat) :=
  let last := add a ((count-1)*16)
  params [p,a,u] ++ [.read (.sp .global) 8 (address a 3072) count,
    .read (.sp .global) 8 (address last 0) h, .read (.sp .global) 8 (address last 8) l]

private theorem offset (a count : Nat) (hc : 0 < count) (hc' : count ≤ 192) :
    address (add a ((count-1)*16)) 0 = address (add a (shl count 4)) (-16) ∧
    address (add a ((count-1)*16)) 8 = address (add a (shl count 4)) (-8) := by
  have h : shl count 4 = count * 16 := by
    change (count <<< 4) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h]
  simp only [address, add, AluOp.apply, ofInt]
  constructor <;> omega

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
  dsimp only
  rw [(offset a count hc hc').1, (offset a count hc hc').2]
  repeat first
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.reached ?_
  have ht := rank h l u hh hl hu
  refine ⟨?_,congrArg some ht.1,congrArg some ht.2⟩
  change e.entry + 18 = 18
  rw [he]

#print axioms lookup_rank
end ExpLUT
