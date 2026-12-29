import SigabaNeoStd.Circuit.Words

/-! Two uses of circuit structure. One three-node reduction, and random sharing. -/
namespace SigabaNeo.Fixed.Examples

set_option autoImplicit false

variable {Γ : List Ty} {t u : Ty} {w : Width}

/-- Syntactic abbreviations for existing wires. No extra operations. -/
def first : View (t :: Γ) t := .wire .here
def second : View (u :: t :: Γ) t := .wire (.prev .here)
def fourth {v z : Ty} : View (v :: z :: u :: t :: Γ) t :=
  .wire (.prev (.prev (.prev .here)))

def low (x : View Γ t) (w : Width) (h : w.n ≤ t.width) : View Γ (.uint w) :=
  .cast (.slice x 0 w (by simpa only [Nat.zero_add] using h)) rfl

def sign (x : View Γ (.sint w.next)) : View Γ .bit :=
  .cast (.slice x w.n one (Nat.le_refl _)) rfl

def inputs (a b q : Val (.uint w)) : Env [.uint w, .uint w, .uint w] :=
  .cons a (.cons b (.cons q .nil))

/--
    s = Add(a,b)
    d = Sub(s,zeroExtend(q))
    r = Select(sign(d),low(s),low(d))

The three context prefixes are [a,b,q], [s,a,b,q], [d,s,a,b,q].
The last selection uses s again without recomputing a+b.
-/
def addMod (w : Width) : Circuit [.uint w, .uint w, .uint w] [.uint w] :=
  .bind (.add first second)
  (.bind (.sub first (.zext fourth w.next (Nat.le_succ _)))
  (.bind (.select (sign first)
      (low second w (Nat.le_succ _))
      (low first w (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
  (.ret (.cons first .nil))))

theorem addMod_shape (w : Width) : (addMod w).nodes = 3 ∧ (addMod w).coins = 0 :=
  ⟨rfl, rfl⟩

private def lo (w : Width) (x : Val t) : Val (.uint w) :=
  ⟨x.data.extractLsb' 0 w.n⟩

private theorem lo_eq (w : Width) (x : Val t) :
    (lo w x).data.toNat = x.data.toNat % 2 ^ w.n := by
  change (x.data.extractLsb' 0 w.n).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private def zq (q : Val (.uint w)) : Val (.uint w.next) :=
  ⟨q.data.setWidth' (Nat.le_succ w.n)⟩

private theorem zq_eq (q : Val (.uint w)) : (zq q).data.toNat = q.data.toNat :=
  BitVec.toNat_setWidth' (Nat.le_succ w.n) _

private theorem sign_eq {n : Nat} (v : BitVec (n + 1)) :
    (v.extractLsb' n 1).msb = v.msb := by
  rw [BitVec.msb_extractLsb', BitVec.msb_eq_getMsbD_zero]
  simp

def result (a b q : Val (.uint w)) : Val (.uint w) :=
  ((addMod w).run (inputs a b q) 0).get .here

private theorem result_eq (a b q : Val (.uint w)) :
    result a b q =
      let s := Val.add a b
      let d := Val.sub s (zq q)
      if d.data.msb then lo w s else lo w d := by
  let s := Val.add a b
  let d := Val.sub s (zq q)
  simp only [result, addMod, Circuit.run, Bundle.map, View.eval, Bundle.get, Op.eval_add,
    Op.eval_sub, Op.eval_select]
  change (if (d.data.extractLsb' w.next.n 1).msb then lo w s else lo w d) = _
  have hs : (d.data.extractLsb' w.next.n 1).msb = d.data.msb := sign_eq d.data
  rw [hs]

/-- The word width and modulus are arbitrary. Inputs must already be reduced. -/
theorem addMod_correct (a b q : Val (.uint w))
    (ha : a.data.toNat < q.data.toNat) (hb : b.data.toNat < q.data.toNat) :
    (result a b q).data.toNat = (a.data.toNat + b.data.toNat) % q.data.toNat := by
  have hq : q.data.toNat < 2 ^ w.n := q.data.isLt
  rw [result_eq]
  dsimp only
  split
  next h =>
    rw [Val.borrow, Val.add_exact, zq_eq] at h
    rw [lo_eq, Val.add_exact, Nat.mod_eq_of_lt (Nat.lt_trans h hq), Nat.mod_eq_of_lt h]
  next h =>
    have hsign := Bool.eq_false_iff.mpr h
    have hd := Val.sub_exact (Val.add a b) (zq q)
    rw [BitVec.toInt_eq_toNat_of_msb hsign, Val.add_exact, zq_eq] at hd
    have hge : a.data.toNat + b.data.toNat ≥ q.data.toNat := by omega
    have hsmall : a.data.toNat + b.data.toNat - q.data.toNat < q.data.toNat := by omega
    have hd' : (Val.sub (Val.add a b) (zq q)).data.toNat =
        a.data.toNat + b.data.toNat - q.data.toNat := by omega
    rw [lo_eq, hd', Nat.mod_eq_of_lt (Nat.lt_trans hsmall hq), Nat.mod_eq_sub_mod hge,
      Nat.mod_eq_of_lt hsmall]

/-- Two references to one fresh sample. -/
def shared : Circuit [] [.bits one, .bits one] :=
  .bind (.uniformBits one) (.ret (.cons first (.cons first .nil)))

/-- Two separate samples, each consumed once. -/
def fresh : Circuit [] [.bits one, .bits one] :=
  .bind (.uniformBits one) (.bind (.uniformBits one)
    (.ret (.cons second (.cons first .nil))))

end SigabaNeo.Fixed.Examples
