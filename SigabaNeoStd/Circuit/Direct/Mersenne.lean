import SigabaNeoStd.Circuit.Direct.Modular
import SigabaNeoStd.Circuit.Direct.Codec

/-! The redundant all-ones encoding, canonical operations, and the
two-half product reduction for coefficients modulo 2^k - 1. -/
namespace SigabaNeo.Circuit.Direct.Mersenne
open Block
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Q (k : Nat) := 2^k-1
abbrev Z (k : Nat) := ZMod (Q k)

variable {k : Nat} {x : Bus} {a b : Z k} {u v p : Nat}

theorem pos (hk : 0 < k) : 0 < Q k :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow hk.ne')

theorem nz (hk : 0 < k) : NeZero (Q k) := ⟨(pos hk).ne'⟩

theorem width (k : Nat) : Q k < 2^k := Nat.sub_lt (by positivity) (by decide)

theorem ones {i : Nat} (hi : i < k) : (Q k).testBit i = true := by
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi]

/-- A wire segment may contain the redundant zero, or a canonical value. -/
def Raw (x : Bus) (p : Nat) {k : Nat} (a : Z k) :=
  ∃ u : Nat, u < 2^k ∧ Holds x p k u ∧ (u : Z k) = a

def At (x : Bus) (p : Nat) {k : Nat} (a : Z k) := Holds x p k a.val

theorem At.raw (hk : 0 < k) (h : At x p a) : Raw x p a := by
  have := nz hk
  exact ⟨a.val,(ZMod.val_lt a).trans (width k),h,ZMod.natCast_zmod_val a⟩

theorem At.bit (h : At x 0 a) (i : Nat) (hi : i < k) : x i = a.val.testBit i := by
  simpa using h i hi

theorem Raw.map {y : Bus} {q : Nat} (h : Raw x p a)
    (f : ∀ i < k, y (q+i) = x (p+i)) : Raw y q a := by
  obtain ⟨u,hu,hx,e⟩ := h
  exact ⟨u,hu,fun i hi => (f i hi).trans (hx i hi),e⟩

theorem At.map {y : Bus} {q : Nat} (h : At x p a)
    (f : ∀ i < k, y (q+i) = x (p+i)) : At y q a :=
  fun i hi => (f i hi).trans (h i hi)

theorem canon_at (h : Raw x 0 a) : At ((canon k).run x) 0 a := by
  obtain ⟨u,hu,hx,rfl⟩ := h
  have r (i : Nat) (hi : i < k) : x i = u.testBit i := by simpa using hx i hi
  have allbits : (all k).run x 0 = true ↔ u = Q k := by
    rw [all_iff]
    constructor
    · intro he
      apply Nat.le_antisymm (by unfold Q;omega)
      apply Nat.le_of_testBit
      intro i hi
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
      rw [← r i hi,he i hi]
    · intro he i hi
      rw [r i hi,he,ones hi]
  intro i hi
  rw [Nat.zero_add,canon,seq_run,mask_bit _ _ hi,pair_run,append_left (by decide : 0 < 1),
    inv_bit,append_right,wire_id,r _ hi,ZMod.val_natCast]
  by_cases he : u = Q k
  · rw [allbits.mpr he,he,Nat.mod_self,Nat.zero_testBit];rfl
  · rw [Bool.eq_false_iff.mpr (mt allbits.mp he),Nat.mod_eq_of_lt (show u < Q k by unfold Q at *;omega)]
    simp

theorem modular_inputs (hu : Holds x 0 k u) (hv : Holds x k k v) :
    let y := (pair (2*k) (wire 0) (wires fun _ => .lit true)).run x
    Holds y 0 k u ∧ Holds y k k v ∧ Holds y (2*k) k (Q k) := by
  simp only [pair_run,wire_id,wires_run]
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [append_left (by omega),hu i hi]
  · rw [append_left (by omega),hv i hi]
  · rw [append_right,ones hi];rfl

theorem add_nat (hu : u < 2^k) (hv : v < 2^k) (hs : u+v < 2*Q k)
    (xu : Holds x 0 k u) (xv : Holds x k k v) :
    Holds ((plusQ k).run x) 0 k ((u+v)%Q k) := by
  obtain ⟨h1,h2,h3⟩ := modular_inputs xu xv
  intro i hi
  rw [Nat.zero_add]
  exact addMod_bit hu hv (width k) hs h1 h2 h3 i hi

theorem plus_at (ha : At x 0 a) (hb : At x k b) : At ((plusQ k).run x) 0 (a+b) := by
  intro i hi
  have := nz (Nat.zero_lt_of_lt hi)
  have a' := ZMod.val_lt a
  have b' := ZMod.val_lt b
  rw [ZMod.val_add]
  exact add_nat (a'.trans (width k)) (b'.trans (width k)) (by omega) ha hb i hi

theorem sub_val (hk : 0 < k) (a b : Z k) : (a-b).val = (a.val+Q k-b.val)%Q k := by
  have := nz hk
  rw [sub_eq_add_neg,ZMod.val_add,ZMod.neg_val',Nat.add_mod_mod,
    Nat.add_sub_assoc (ZMod.val_lt b).le]

theorem minus_at (ha : At x 0 a) (hb : At x k b) : At ((minusQ k).run x) 0 (a-b) := by
  intro i hi
  have hk := Nat.zero_lt_of_lt hi
  have := nz hk
  obtain ⟨h1,h2,h3⟩ := modular_inputs ha hb
  rw [Nat.zero_add,sub_val hk]
  exact subMod_bit (ZMod.val_lt a) (ZMod.val_lt b) (width k) h1 h2 h3 i hi

theorem halves (k n : Nat) :
    (n%2^k+n/2^k)%Q k = n%Q k := by
  have h : n%2^k+n/2^k+Q k*(n/2^k) = n := by
    rw [Nat.add_assoc,Nat.add_comm (n/2^k),← Nat.succ_mul,show (Q k).succ = 2^k by
      have h : 0 < 2^k := by positivity
      unfold Q;omega,Nat.mod_add_div]
  exact (Nat.add_mul_mod_self_left _ _ _).symm.trans (congrArg (· % Q k) h)

theorem times_at (ha : Raw x 0 a) (hb : Raw x k b) : At ((timesQ k).run x) 0 (a*b) := by
  obtain ⟨u,hu,xu,rfl⟩ := ha
  obtain ⟨v,hv,xv,rfl⟩ := hb
  intro i hi
  have hk := Nat.zero_lt_of_lt hi
  have hq := pos hk
  let y := (mul k (2*k)).run x
  have low : Holds y 0 k (u*v%2^k) := by
    intro j hj
    rw [Nat.zero_add,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    exact full_mul hu hv xu xv j (by omega)
  have high : Holds y k k (u*v/2^k) := by
    intro j hj
    rw [Nat.testBit_div_two_pow,Nat.add_comm j k]
    exact full_mul hu hv xu xv _ (by omega)
  have h1 := Nat.mod_lt (u*v) (by positivity : 0 < 2^k)
  have h2 : u*v/2^k < Q k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (Nat.mul_lt_mul_of_le_of_lt (by unfold Q;omega) hv hq)
  rw [← Nat.cast_mul,ZMod.val_natCast,← halves]
  exact add_nat h1 (h2.trans (width k)) (by unfold Q at *;omega) low high i hi

theorem negate_at (h : At x 0 a) : At ((negateQ k).run x) 0 (-a) := by
  rw [negateQ,binary_run,constant_run,wire_id,← zero_sub]
  apply minus_at
  · intro i hi
    rw [Nat.zero_add,append_left hi,ZMod.val_zero]
  · exact h.map (by intro i hi;rw [append_right,Nat.zero_add])

theorem signed_at (h : At x 1 a) :
    At ((signedQ k).run x) 0 (if x 0 then -a else a) := by
  have hn := negate_at (x := (wire 1).run x) (a := a)
    (h.map (by intro i hi;rw [wire_at,Nat.zero_add]))
  intro i hi
  rw [Nat.zero_add,signedQ,seq_run,mux_bit _ _ hi,pair_run,wire_id,
    append_left (by decide : 0<1),append_right,Nat.add_assoc,append_right,pair_run,
    append_left hi,append_right,seq_run,hn.bit i hi,wire_at,h i hi]
  split <;> rfl

end SigabaNeo.Circuit.Direct.Mersenne
