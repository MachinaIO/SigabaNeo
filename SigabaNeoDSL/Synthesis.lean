import SigabaNeo.Trusted.Circuit.Controller

/-!
# Constructive synthesis over a fixed interface

A total reference compiler for finite Boolean functions. The resulting net contains
only wiring, literals and NAND. The split tree can be exponential, so a structured
implementation should supply a smaller net and prove the same equation.
-/

namespace SigabaNeo.Fixed.Net
set_option autoImplicit false
variable {n m : Nat}

/-- Split on the most significant remaining bit. The other wires feed both children. -/
def splitBit (yes no : Net (BitVec n) Bool) : Net (BitVec (n+1)) Bool :=
  .seq (.pair (.seq (.resize n) yes) (.pair (.seq (.resize n) no) (.get n)))
    (.seq (.pair (.seq (.pair .fst (.seq .snd .snd)) .nand)
      (.seq (.pair (.seq .snd .fst) (.seq (.seq .snd .snd) (.seq (.pair .id .id) .nand))) .nand)) .nand)

theorem splitBit_eval (a b : Net (BitVec n) Bool) (x : BitVec (n+1)) :
    (splitBit a b).eval x =
      if x.msb then a.eval (x.setWidth n) else b.eval (x.setWidth n) := by
  rw [BitVec.msb_eq_getLsbD_last, Nat.add_sub_cancel]
  simp only [splitBit, eval]
  cases x.getLsbD n <;> simp

theorem splitBit_count (a b : Net (BitVec n) Bool) :
    (splitBit a b).schedule.count = a.schedule.count + b.schedule.count + 4 := by
  simp [splitBit, schedule, Schedule.count]

def truth : (n : Nat) → (BitVec n → Bool) → Net (BitVec n) Bool
  | 0, f => .lit (f 0)
  | n+1, f => splitBit (truth n (fun x => f (BitVec.cons true x)))
                         (truth n (fun x => f (BitVec.cons false x)))

theorem truth_eval (f : BitVec n → Bool) (x : BitVec n) :
    (truth n f).eval x = f x := by
  induction n with
  | zero => rw [BitVec.eq_nil x]; rfl
  | succ n ih =>
    rw [truth, splitBit_eval, ih, ih]
    cases h : x.msb <;> simpa [h] using congrArg f (BitVec.cons_msb_setWidth x)

theorem truth_count (f : BitVec n → Bool) :
    (truth n f).schedule.count = 4 * (2^n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [truth, splitBit_count, ih, ih, Nat.pow_succ]
    have h : 0 < 2 ^ n := Nat.two_pow_pos _
    omega

def table : (m : Nat) → (BitVec n → BitVec m) → Net (BitVec n) (BitVec m)
  | 0, _ => .seq (.lit false) (.seq .word (.resize 0))
  | m+1, f =>
    .seq (.pair (truth n fun x => (f x).msb) (table m fun x => (f x).setWidth m)) .cons

theorem table_eval (f : BitVec n → BitVec m) (x : BitVec n) :
    (table m f).eval x = f x := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih => simp only [table, eval, truth_eval, ih, BitVec.cons_msb_setWidth]

theorem table_count (f : BitVec n → BitVec m) :
    (table m f).schedule.count = m * (4 * (2^n - 1)) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    simp only [table, schedule, Schedule.count, truth_count, ih, Nat.succ_mul]
    simp [Nat.add_comm]

end SigabaNeo.Fixed.Net

namespace SigabaNeo.Fixed
set_option autoImplicit false
variable {n m : Nat}

def lower (f : BitVec n → BitVec m) : Circuit [padded n] [padded m] :=
  .bind (t := padded m) (.circuit (.word (.wire .here))
    (.seq (.resize n) (.seq (.table m f) (.resize (m+1)))))
    (.ret (.cons (.wire .here) .nil))

theorem lower_run (f : BitVec n → BitVec m) (x : BitVec n) (r : BitVec (lower f).coins) :
    (lower f).run (framed x) r = framed (f x) := by
  simp [lower, Circuit.run, framed, Bundle.map, Bundle.get, Op.eval, Sources.eval,
    View.eval, Net.eval, Net.table_eval, padded, Ty.width]

theorem lower_work (f : BitVec n → BitVec m) :
    (lower f).work = m * (4 * (2 ^ n - 1)) := by
  simp [lower, Circuit.work, Op.work, Op.schedule, Net.schedule, Schedule.count, Net.table_count]

end SigabaNeo.Fixed

namespace SigabaNeo.Circuit
open Cslib
set_option autoImplicit false
variable {ops : Nat}

theorem reply_inj (q : Query ops) : Function.Injective (reply q) := by
  cases q with
  | inr _ => exact fun _ _ h => h
  | inl n =>
    intro i j h
    change Fixed.word (BitVec.ofNat (n.log2 + 1) i.val) =
      Fixed.word (BitVec.ofNat (n.log2 + 1) j.val) at h
    have e := congrArg BitVec.toNat (Fixed.word_inj h)
    change Fin (n+1) at i j
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) Nat.lt_log2_self),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) Nat.lt_log2_self)] at e
    exact Fin.ext e

namespace Controller
noncomputable section

private def recover (q : Query ops) : List Bool → Answer ops q :=
  letI : Nonempty (Answer ops q) := by cases q <;> exact inferInstance
  Function.invFun (reply q)

private theorem recover_reply (q : Query ops) (r : Answer ops q) :
    recover q (reply q r) = r := by
  let : Nonempty (Answer ops q) := by cases q <;> exact inferInstance
  unfold recover
  exact Function.leftInverse_invFun (reply_inj q) r

/-- Evaluate the interaction only through the supplied replies. -/
def observe (p : Process ops) : List (List Bool) → Event ops
  | [] => match p with
    | .pure x => .inl x
    | .liftBind q _ => .inr q
  | r :: rs => match p with
    | .pure x => .inl x
    | .liftBind q k => observe (k (recover q r)) rs

def event (p : Program ops) (history : List (List Bool)) : Event ops :=
  match history with
  | [] => .inl []
  | x :: replies => observe (p.runOracle x) replies

private theorem unpack (bs : List Bool) : Fixed.word (BitVec.ofBoolListLE bs) = bs := by
  apply List.ext_getElem (by simp [Fixed.word])
  intro i hi hj
  simp [Fixed.word, ← BitVec.getLsbD_eq_getElem, List.getD]

def signal (p : Program ops) (n : Nat) (x : BitVec n) : Nat :=
  Encodable.encode (event p (Function.invFun encodeTuple (Fixed.word x)))

/-- Pick one output width for all input words of the same public length. -/
def bits (p : Program ops) (n : Nat) : Nat :=
  Finset.univ.sup fun i : Fin (2^n) => (signal p n (BitVec.ofFin i)).log2 + 1

theorem fits (p : Program ops) (n : Nat) (x : BitVec n) :
    signal p n x < 2 ^ bits p n :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide)
    (Finset.le_sup (f := fun i : Fin (2^n) => (signal p n (BitVec.ofFin i)).log2 + 1) (Finset.mem_univ x.toFin)))

def compile (p : Program ops) : Controller ops where
  width := bits p
  logic n := Fixed.lower (fun x : BitVec n => BitVec.ofNat (bits p n) (signal p n x))
  deterministic _ := rfl

theorem compile_gates (p : Program ops) (n : Nat) :
    (compile p).gates n = bits p n * (4 * (2 ^ n - 1)) :=
  Fixed.lower_work (fun x : BitVec n => BitVec.ofNat (bits p n) (signal p n x))

theorem compile_read (p : Program ops) (h : List (List Bool)) :
    (compile p).read h = Encodable.encode (event p h) := by
  simp only [read, compile]
  let n := (encodeTuple h).length
  let x := BitVec.ofBoolListLE (encodeTuple h)
  have e := Fixed.lower_run (fun y : BitVec n => BitVec.ofNat (bits p n) (signal p n y)) x 0
  refine (congrArg (fun v : Fixed.Env [Fixed.padded (bits p n)] => (v.get .here).data.toNat) e).trans ?_
  change ((BitVec.ofNat (bits p n) (signal p n x)).setWidth (bits p n + 1)).toNat = _
  rw [BitVec.toNat_setWidth_of_le (Nat.le_succ _), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (fits _ _ _)]
  dsimp [x, n]
  unfold signal
  rw [unpack, Function.leftInverse_invFun encodeTuple_injective h]

theorem compile_correct (p : Program ops) : (compile p).Implements p := by
  intro x
  suffices ∀ (a : Process ops) (h : List (List Bool)),
      (∀ rs, event p (h ++ rs) = observe a rs) → (compile p).Executes h a from
    this (p.runOracle x) [x] (fun _ => rfl)
  intro a
  induction a with
  | pure y =>
    intro h e
    apply Executes.done
    rw [compile_read, ← List.append_nil h, e]
    rfl
  | liftBind q k ih =>
    intro h e
    apply Executes.ask
    · rw [compile_read, ← List.append_nil h, e]
      rfl
    intro r
    apply ih r
    intro rs
    rw [List.append_assoc, e, List.singleton_append, observe, recover_reply]

/-- Temporary proof witness for existing nonconstant submissions.
No report or executable lowering uses this witness. -/
def proofWitness (P : Primitive) (g : Implementation) (k : Nat) (a : P.Alg) : Controller ops :=
  compile ⟨g, (P.sig a).name, k⟩

end
end Controller
end SigabaNeo.Circuit
