import SigabaNeoStd.Circuit.Unsigned.Share

/-! Lifting a calculation to a larger context without duplicating its
arguments in the expanded circuit. -/
namespace SigabaNeo.Fixed.Unsigned.Word
variable {C : Context} {m n k l : ℕ}

theorem share_eq (a : Word C n) (b : Word C m)
    (f : {D : Context} → Word D n → Word D m → Word D l)
    (r : C.Input) (v : BitVec l)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D n) (y : Word D m),
      x.bits s = a.bits r → y.bits s = b.bits r → (f x y).bits s = v) :
    (a.share b f).bits r = v :=
  step (D := C.extend n m) ((a.bits r,b.bits r),r) (first C n m) (second C n m) rfl rfl

def shareThree (a : Word C n) (b : Word C m) (c : Word C k)
    (f : {D : Context} → Word D n → Word D m → Word D k → Word D l) : Word C l :=
  a.share (b.cat c) fun x yz => f x (yz.slice k m) (yz.slice 0 k)

theorem shareThree_eq (a : Word C n) (b : Word C m) (c : Word C k)
    (f : {D : Context} → Word D n → Word D m → Word D k → Word D l)
    (r : C.Input) (v : BitVec l)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D n) (y : Word D m) (z : Word D k),
      x.bits s = a.bits r → y.bits s = b.bits r → z.bits s = c.bits r → (f x y z).bits s = v) :
    (a.shareThree b c f).bits r = v := by
  unfold shareThree
  apply share_eq
  intro D s x yz hx hyz
  apply step s _ _ _ hx
  · rw [bits_slice,hyz,bits_cat,BitVec.extractLsb'_append_eq_left]
  · rw [bits_slice,hyz,bits_cat,BitVec.extractLsb'_append_eq_right]

theorem value_shareThree_eq (a b c : U64 C)
    (f : {D : Context} → U64 D → U64 D → U64 D → U64 D) (r : C.Input) (v : UInt64)
    (step : ∀ {D : Context} (s : D.Input) (x y z : U64 D),
      x.value s = a.value r → y.value s = b.value r → z.value s = c.value r →
        (f x y z).value s = v) :
    (a.shareThree b c f).value r = v := by
  apply UInt64.toBitVec_inj.mp
  change (a.shareThree b c f).bits r = v.toBitVec
  apply shareThree_eq
  intro D s x y z hx hy hz
  exact congrArg UInt64.toBitVec (step s x y z (UInt64.toBitVec_inj.mp hx)
    (UInt64.toBitVec_inj.mp hy) (UInt64.toBitVec_inj.mp hz))

end SigabaNeo.Fixed.Unsigned.Word
