import SigabaNeoStd.Circuit.Unsigned.Net
import SigabaNeoStd.Circuit.Unsigned.Term

/-! # Compositional unsigned words

Every constructor builds an actual NAND net and an equation in the fixed
submission language. Its proof relates them on every input of the declared width.
-/
namespace SigabaNeo.Fixed.Unsigned

open Paper

structure Context where
  wires : WireTy
  scope : Scope
  bind : wires.Value → Values scope

abbrev Context.Input (C : Context) := C.wires.Value

structure Word (C : Context) (n : ℕ) where
  net : Net C.wires (.vec n)
  term : Term C.scope ℕ
  exact : ∀ x, term.eval (C.bind x) = (net.eval x).toNat

structure Flag (C : Context) where
  net : Net C.wires .bit
  term : Term C.scope ℕ
  exact : ∀ x, term.eval (C.bind x) = (net.eval x).toNat

variable {C : Context} {n m : ℕ}

def Flag.test (f : Flag C) (x : C.Input) : Bool := f.net.eval x

def Flag.inv (f : Flag C) : Flag C where
  net := .seq f.net Net.inv
  term := .sub (.nat 1) f.term
  exact x := by
    rw [Term.eval, f.exact]
    cases h : f.net.eval x <;> simp [Net.inv, Net.eval, h, Term.eval]

@[simp] theorem Flag.test_inv (f : Flag C) (x : C.Input) :
    f.inv.test x = !f.test x := by simp [inv, test, Net.inv, Net.eval]

def Flag.and (f g : Flag C) : Flag C where
  net := .seq (.pair f.net g.net) Net.band
  term := .mul f.term g.term
  exact x := by
    rw [Term.eval, f.exact, g.exact]
    cases hf : f.net.eval x <;> cases hg : g.net.eval x <;>
      simp [Net.band, Net.inv, Net.eval, hf, hg]

@[simp] theorem Flag.test_and (f g : Flag C) (x : C.Input) :
    (f.and g).test x = (f.test x && g.test x) := by simp [and, test, Net.band, Net.inv, Net.eval]

def Flag.or (f g : Flag C) : Flag C := (f.inv.and g.inv).inv

@[simp] theorem Flag.test_or (f g : Flag C) (x : C.Input) :
    (f.or g).test x = (f.test x || g.test x) := by simp [or]

def Flag.lit (b : Bool) : Flag C := ⟨.lit b, .nat b.toNat, fun _ => rfl⟩

@[simp] theorem Flag.test_lit (b : Bool) (x : C.Input) : (Flag.lit b).test x = b := rfl

def Flag.word (f : Flag C) : Word C 1 :=
  ⟨.seq f.net .word,f.term,fun x ↦ by
    rw [Net.eval,Net.eval,BitVec.toNat_ofBool,f.exact]⟩

namespace Word

def bits (a : Word C n) (x : C.Input) : BitVec n := a.net.eval x

def constant (n v : ℕ) : Word C n where
  net := Net.literal (BitVec.ofNat n v)
  term := .nat (v % 2^n)
  exact x := by rw [Net.literal_spec, BitVec.toNat_ofNat]; rfl

@[simp] theorem bits_constant (x : C.Input) (n v : ℕ) :
    (constant n v).bits x = BitVec.ofNat n v := Net.literal_spec _ _

theorem constant_work (n v : ℕ) : (constant (C:=C) n v).net.schedule.count = 0 :=
  Net.literal_work _

/-- A single input pin costs no NAND gates. -/
def pin (a : Word C n) (i : ℕ) : Flag C where
  net := .seq a.net (.get i)
  term := Formula.slice n i 1 a.term
  exact x := by
    rw [Formula.eval_slice _ _ _ _ _ (by rw [a.exact]; exact BitVec.isLt _),a.exact,
      Net.eval,Net.eval,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,pow_one]
    have := Nat.mod_lt ((a.net.eval x).toNat/2^i) (by decide : 0 < 2)
    by_cases h : (a.net.eval x).toNat / 2^i % 2 = 1
    · rw [decide_eq_true h]; exact h
    · rw [decide_eq_false h,Bool.toNat_false]; omega

theorem test_pin (a : Word C n) (i : ℕ) (x : C.Input) :
    (a.pin i).test x = decide ((a.bits x).toNat / 2^i % 2 = 1) := by
  exact Nat.testBit_eq_decide_div_mod_eq

def slice (a : Word C n) (off len : ℕ) : Word C len where
  net := .seq a.net (Net.extract n off len)
  term := Formula.slice n off len a.term
  exact x := by
    rw [Net.eval, Net.extract_spec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Formula.eval_slice _ _ _ _ _ (by rw [a.exact]; exact BitVec.isLt _), a.exact]

@[simp] theorem bits_slice (a : Word C n) (off len : ℕ) (x : C.Input) :
    (a.slice off len).bits x = (a.bits x).extractLsb' off len := Net.extract_spec _ _ _

theorem slice_work (a : Word C n) (off len : ℕ) :
    (a.slice off len).net.schedule.count = a.net.schedule.count := by
  change a.net.schedule.count + (Net.extract n off len).schedule.count = _
  rw [Net.extract_work,Nat.add_zero]

def cat (hi : Word C m) (lo : Word C n) : Word C (m+n) where
  net := .seq (.pair hi.net lo.net) (Net.append m n)
  term := .add (.mul hi.term (.nat (2^n))) lo.term
  exact x := by
    rw [Net.eval, Net.eval, Net.append_spec, BitVec.toNat_append_eq_mul_add,
      Term.eval, Term.eval, Term.eval, hi.exact, lo.exact]

@[simp] theorem bits_cat (hi : Word C m) (lo : Word C n) (x : C.Input) :
    (hi.cat lo).bits x = hi.bits x ++ lo.bits x := Net.append_spec _ _

theorem cat_work (hi : Word C m) (lo : Word C n) :
    (hi.cat lo).net.schedule.count = hi.net.schedule.count + lo.net.schedule.count := by
  change hi.net.schedule.count + lo.net.schedule.count + (Net.append m n).schedule.count = _
  rw [Net.append_work,Nat.add_zero]

def add (a b : Word C n) : Word C n where
  net := .seq (.pair a.net b.net) (.seq (Net.ripple n) .snd)
  term := .snd (Formula.divMod (.add a.term b.term) n 1)
  exact x := by
    rw [Net.eval, Net.eval, Net.eval, Net.ripple_spec, Net.eval, BitVec.toNat_add,
      Term.eval, Formula.eval_divMod, Term.eval, a.exact, b.exact]
    rw [Term.eval, a.exact, b.exact, pow_succ]
    have := (a.bits x).isLt
    have := (b.bits x).isLt
    unfold bits at *
    omega

theorem add_work (a b : Word C (n+1)) :
    (a.add b).net.schedule.count = a.net.schedule.count + b.net.schedule.count + (5+n*9) := by
  change a.net.schedule.count + b.net.schedule.count + (Net.add (n+1)).schedule.count = _
  rw [Net.add_work ⟨n+1,Nat.succ_pos _⟩]
  rfl

@[simp] theorem bits_add (a b : Word C n) (x : C.Input) :
    (a.add b).bits x = a.bits x + b.bits x := by
  change ((Net.ripple n).eval (a.bits x, b.bits x)).2 = _
  rw [Net.ripple_spec]

def sub (a b : Word C n) : Word C n where
  net := .seq (.pair a.net b.net) (Net.subCore n)
  term := .snd (Formula.divMod (.add (.sub (.nat (2^n)) b.term) a.term) n 1)
  exact x := by
    rw [Net.eval, Net.eval, Net.subCore_spec, BitVec.toNat_sub, Term.eval,
      Formula.eval_divMod, Term.eval, Term.eval, Term.eval, b.exact, a.exact]
    rw [Term.eval, Term.eval, Term.eval, b.exact, a.exact, pow_succ]
    have := (a.net.eval x).isLt
    omega

@[simp] theorem bits_sub (a b : Word C n) (x : C.Input) :
    (a.sub b).bits x = a.bits x - b.bits x := Net.subCore_spec _ _

def fullMul (a b : Word C n) (hn : 0 < n) : Word C (n+n) where
  net := .seq (.pair a.net b.net) (Net.mul n)
  term := .mul a.term b.term
  exact x := by
    rw [Term.eval, a.exact, b.exact, Net.eval, Net.eval]
    exact (Net.mul_spec ⟨n, hn⟩ _ _).symm

theorem bits_fullMul (a b : Word C n) (hn : 0 < n) (x : C.Input) :
    ((a.fullMul b hn).bits x).toNat = (a.bits x).toNat * (b.bits x).toNat :=
  Net.mul_spec ⟨n, hn⟩ _ _

def lt (a b : Word C n) : Flag C where
  net := .seq (.pair a.net b.net) (Net.ult n)
  term := .sub (.nat 1) (Formula.ge a.term b.term)
  exact x := by
    rw [Net.eval, Net.eval, Net.ult_spec, Term.eval, Term.eval, Formula.eval_ge, a.exact, b.exact]
    split <;> simp [*, show ∀ u v : ℕ, u < v ↔ ¬ v ≤ u from fun _ _ => not_le.symm]

@[simp] theorem test_lt (a b : Word C n) (x : C.Input) :
    (a.lt b).test x = decide ((a.bits x).toNat < (b.bits x).toNat) := Net.ult_spec _ _

def eq (a b : Word C n) : Flag C where
  net := .seq (.pair a.net b.net) (Net.equal n)
  term := .mul (Formula.ge a.term b.term) (Formula.ge b.term a.term)
  exact x := by
    rw [Net.eval, Net.eval, Net.equal_spec, Term.eval, Formula.eval_ge, Formula.eval_ge,
      a.exact, b.exact]
    by_cases h : a.net.eval x = b.net.eval x
    · simp [h]
    · have hne := mt BitVec.toNat_inj.mp h
      rw [decide_eq_false h, Bool.toNat_false]
      split_ifs <;> first | rfl | omega

@[simp] theorem test_eq (a b : Word C n) (x : C.Input) :
    (a.eq b).test x = decide (a.bits x = b.bits x) := Net.equal_spec _ _

def choose (f : Flag C) (a b : Word C n) : Word C n where
  net := .seq (.pair (.pair a.net b.net) f.net) (Net.mux n)
  term := .add (.mul f.term a.term) (.mul (.sub (.nat 1) f.term) b.term)
  exact x := by
    rw [Net.eval, Net.eval, Net.eval, Net.mux_spec]
    simp only [Term.eval, a.exact, b.exact, f.exact]
    cases f.net.eval x <;> simp

@[simp] theorem bits_choose (f : Flag C) (a b : Word C n) (x : C.Input) :
    (choose f a b).bits x = if f.test x then a.bits x else b.bits x := Net.mux_spec _ _ _

end Word
end SigabaNeo.Fixed.Unsigned
