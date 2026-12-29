import SigabaNeoStd.Circuit.Direct.Modular

/-! Word arithmetic with a twiddle factor, including both outputs of
the Gentleman–Sande and Cooley–Tukey butterflies. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

structure Triple (x : Bus) (w a b q : Nat) : Prop where
  left : Holds x 0 w a
  right : Holds x w w b
  modulus : Holds x (2*w) w q

structure Quad (x : Bus) (w a b t q : Nat) : Prop where
  left : Holds x 0 w a
  right : Holds x w w b
  twist : Holds x (2*w) w t
  modulus : Holds x (3*w) w q

variable {x : Bus} {w a b t q : Nat}

theorem Quad.withProduct (h : Quad x w a b t q) (hb : b < q) (ht : t < q) (hq : q < 2^w) :
    Triple ((pair w (wire 0) (pair w (seq (wire w) (mulMod w)) (wire (3*w)))).run x)
      w a (b*t%q) q := by
  rw [pair_run,wire_id,pair_run,seq_run]
  constructor
  · intro i hi
    rw [Nat.zero_add,append_left hi]
    simpa using h.left i hi
  · intro i hi
    rw [append_right,append_left hi]
    apply mulMod_bit (by omega) (by omega) hq (by omega) _ _ _ i hi
    · intro j hj; rw [wire_at,Nat.zero_add,h.right j hj]
    · intro j hj; rw [wire_at,show w+(w+j)=2*w+j by omega,h.twist j hj]
    · intro j hj; rw [wire_at,show w+(2*w+j)=3*w+j by omega,h.modulus j hj]
  · intro i hi
    rw [show 2*w+i=w+(w+i) by omega,append_right,append_right,wire_at,h.modulus i hi]

theorem Triple.add (h : Triple x w a b q) (ha : a < q) (hb : b < q) (hq : q < 2^w) :
    Holds ((addMod w).run x) 0 w ((a+b)%q) := by
  intro i hi
  rw [Nat.zero_add]
  exact addMod_bit (by omega) (by omega) hq (by omega) h.left h.right h.modulus i hi

theorem Triple.sub (h : Triple x w a b q) (ha : a < q) (hb : b < q) (hq : q < 2^w) :
    Holds ((subMod w).run x) 0 w ((a+q-b)%q) := by
  intro i hi
  rw [Nat.zero_add]
  exact subMod_bit ha hb hq h.left h.right h.modulus i hi

theorem Triple.mul (h : Triple x w a b q) (ha : a < q) (hb : b < q) (hq : q < 2^w) :
    Holds ((mulMod w).run x) 0 w (a*b%q) := by
  intro i hi
  rw [Nat.zero_add]
  exact mulMod_bit (by omega) (by omega) hq (by omega) h.left h.right h.modulus i hi

theorem Quad.mulAdd (h : Quad x w a b t q) (ha : a < q) (hb : b < q) (ht : t < q)
    (hq : q < 2^w) : Holds ((mulAddMod w).run x) 0 w ((a+b*t)%q) := by
  rw [mulAddMod,seq_run,← Nat.add_mod_mod]
  exact (h.withProduct hb ht hq).add ha (Nat.mod_lt _ (by omega)) hq

theorem Quad.ct (h : Quad x w a b t q) (ha : a < q) (hb : b < q) (ht : t < q)
    (hq : q < 2^w) :
    Holds ((butterflyCT w).run x) 0 w ((a+b*t)%q) ∧
    Holds ((butterflyCT w).run x) w w ((a+q-b*t%q)%q) := by
  have e := h.withProduct hb ht hq
  have he := e.sub ha (Nat.mod_lt _ (by omega)) hq
  have hf := h.mulAdd ha hb ht hq
  rw [mulAddMod,seq_run] at hf
  rw [butterflyCT,seq_run,pair_run]
  constructor
  · intro i hi
    rw [append_left (by omega : 0+i<w)]
    exact hf i hi
  · intro i hi
    rw [append_right]
    simpa using he i hi

theorem Quad.gs (h : Quad x w a b t q) (ha : a < q) (hb : b < q) (ht : t < q)
    (hq : q < 2^w) :
    Holds ((butterflyGS w).run x) 0 w ((a+b)%q) ∧
    Holds ((butterflyGS w).run x) w w ((a+q-b)*t%q) := by
  let r := append (2*w) (pins 0) (pins (3*w))
  have h₀ : Triple (Pin.read x ∘ r) w a b q := by
    constructor
    · intro i hi
      simp only [r,Function.comp_apply,append_left (by omega : i<2*w),pins,Pin.read,Nat.zero_add]
      simpa using h.left i hi
    · intro i hi
      simp only [r,Function.comp_apply,append_left (by omega : w+i<2*w),pins,Pin.read,Nat.zero_add]
      exact h.right i hi
    · intro i hi
      simp only [r,Function.comp_apply,append_right,pins,Pin.read,h.modulus i hi]
  have h₁ : Triple ((pair w (via r (subMod w)) (wire (2*w))).run x) w ((a+q-b)%q) t q := by
    rw [pair_run,via_run]
    constructor
    · intro i hi
      rw [append_left (by omega : 0+i<w)]
      exact h₀.sub ha hb hq i hi
    · intro i hi
      rw [append_right,wire_at,h.twist i hi]
    · intro i hi
      rw [show 2*w+i=w+(w+i) by omega,append_right,wire_at,
        show 2*w+(w+i)=3*w+i by omega,h.modulus i hi]
  unfold butterflyGS
  dsimp only
  rw [pair_run,seq_run]
  constructor
  · intro i hi
    rw [append_left (by omega : 0+i<w),via_run]
    exact h₀.add ha hb hq i hi
  · intro i hi
    rw [append_right,← Nat.mod_mul_mod]
    simpa only [Nat.zero_add] using h₁.mul (Nat.mod_lt _ (by omega)) ht hq i hi

end SigabaNeo.Circuit.Direct.Block
