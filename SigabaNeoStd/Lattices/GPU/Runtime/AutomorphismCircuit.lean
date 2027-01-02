import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Automorphism
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.PowerCircuit
import Mathlib.FieldTheory.Finite.Basic

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire Coord

namespace Automorphism

variable {C : Context} {v : Input}

/-- The period is public. The candidate, the check and the permutation depend
on the index pins. One modular power suffices for all polynomial lanes. -/
private def candidate (v : Input) := v.k ^ (v.s.period.totient-1) % v.s.period

private theorem candidate_ok (h : Valid v) (ok : v.gcd = 1) :
    v.k * candidate v ≡ 1 [MOD v.s.period] := by
  have hp := Nat.totient_pos.mpr h.shape.period.1
  rw [candidate,Nat.ModEq,Nat.mul_mod_mod,← pow_succ',Nat.sub_add_cancel hp]
  exact Nat.ModEq.pow_totient (show v.k.Coprime v.s.period from ok)

private theorem undo_eq (h : Valid v) (ok : v.gcd = 1) (no : v.eval = false) (i : ℕ) :
    v.undo i = i/v.s.degree*v.s.degree + v.s.j i*candidate v%v.s.degree := by
  have : NeZero v.s.degree := ⟨h.shape.degree.ne'⟩
  have e := (candidate_ok h ok).of_dvd (show v.s.degree ∣ v.s.period from dvd_mul_left ..)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one] at e
  simp only [Input.undo,no,Bool.false_eq_true,ite_false,combine,id,turn,inv,
    ZMod.inv_eq_of_mul_eq_one _ _ _ e,ZMod.val_natCast,Nat.mul_mod_mod,Shape.j]

private def result (v : Input) (k b : NatWire C) (z : Bus C) (i : ℕ) :=
  let n := v.s.degree
  if v.eval then
    let e := ((lit (v.s.exponent i)).mul k).rem v.s.period
    gather n (8*v.s.width) (e.shr 1) fun j ↦ z (v.s.position i (BitReverse.rev n j))
  else
    let j := ((lit (v.s.j i)).mul b).rem n
    let a := gather n (8*v.s.width) j fun l ↦ z (i/n*n+l)
    let t := (j.mul k).rem v.s.period
    let q := v.s.q i
    t.share (a.rem q) fun dst y ↦ mux (dst.lt (lit n)) y (((lit q).sub y).rem q)

private theorem result_eq (v : Input) (h : Valid v) (k b : NatWire C) (z : Bus C)
    (r : C.Input) (hk : k.read r = v.k) (hb : b.read r = candidate v)
    (hz : ∀ i < v.s.count, (z i).read r = v.s.atWord v.x i)
    (ok : v.gcd = 1) (i : ℕ) (hi : i < v.s.count) :
    (result v k b z i).read r = v.word (v.undo i) := by
  rw [result,Input.word]
  split
  · rename_i yes
    have e : v.undo i = i := by rw [Input.undo,ite_eq_left yes]
    rw [e,read_gather,read_shr,pow_one,read_rem,read_mul,read_lit,hk,← Input.e,
      ite_eq_left (half_lt h i),← Input.src,hz _ (h.src hi yes)]
    exact Nat.mod_mod ..
  · rename_i no
    have back := undo_eq h ok (Bool.eq_false_iff.mpr no) i
    let j := v.s.j i*candidate v%v.s.degree
    have lt : j < v.s.degree := Nat.mod_lt _ h.shape.degree
    have hj : v.s.j (v.undo i) = j := by rw [Shape.j,back,packedMod _ lt]
    have hq : v.s.q (v.undo i) = v.s.q i := by rw [Shape.q,Shape.limb,back,packedDiv _ lt]; rfl
    have hu := (h.permutation ok).2.bound _ hi
    apply read_share
    intro D s dst y hd hy
    rw [read_rem,read_mul,read_rem,read_mul,read_lit,hk,hb] at hd
    rw [read_rem,read_gather,read_rem,read_mul,read_lit,hb,ite_eq_left lt,← back,
      hz _ hu] at hy
    simp only [read_mux,test_lt,read_lit,read_rem,read_sub,hd,hy,decide_eq_true_eq,
      Shape.residue,Input.target,hj,hq,Shape.atWord,Shape.matrix,Buffer.get,Nat.mod_mod]
    rfl

def operator (v : Input) : Operator 2 where
  name := ⟨"RingAutomorphism",by decide⟩
  image := ringAutomorphismArt
  apply x y :=
    let u := {v with index := x 0, x := y}
    ⟨u.call,u.value,u.status⟩
  gates x y :=
    let k := Network.load x 8 0
    let b := power k (v.s.period.totient-1) v.s.period
    k.wire.shareThree b.wire (ports v.s.width v.s.count y) fun a l z ↦
      let idx := ofWord a
      let back := ofWord l
      Word.choose (((idx.mul back).rem v.s.period).eq (lit (1%v.s.period)))
        (reply v.s.width v.s.count (result v idx back (lane v.s.width z)))
        (reply v.s.width v.s.count (fun _ ↦ lit 0) (lit 2))

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with index := values x r 0, x := values y r}
  have hu : Valid u := ⟨h.shape,h.radix⟩
  apply Word.shareThree_eq
  intro D s a l z ha hl hz
  have hk : (ofWord a).read s = u.k := by
    rw [read_ofWord,ha]
    exact read_load ..
  have hb : (ofWord l).read s = candidate u := by
    rw [read_ofWord,hl]
    change (power (Network.load x 8 0) _ _).read r = _
    rw [power_eq,read_load]
    rfl
  dsimp only
  erw [Word.bits_choose]
  simp only [NatWire.test_eq,read_rem,read_mul,hk,hb,read_lit,decide_eq_true_eq]
  change (if u.k * candidate u % u.s.period = 1%u.s.period then _ else _) =
    ReplyCodec.join (u.s.width*u.s.count) (.single u.status (u.call.output u.value).encode)
  by_cases ok : u.k * candidate u % u.s.period = 1%u.s.period
  · erw [ite_eq_left ok]
    have hunit : u.gcd = 1 := Nat.coprime_of_mul_modEq_one (candidate u) ok
    rw [Input.status,ite_eq_left hunit]
    apply Network.output_eq
    intro i hi
    rw [Input.value,ite_eq_left hunit]
    apply result_eq u hu _ _ _ s hk hb _ hunit i hi
    intro j hj
    rw [read_lane,hz,ports_at _ _ _ hj]
    rfl
  · erw [ite_eq_right ok]
    have no : u.gcd ≠ 1 := fun hunit ↦ ok (candidate_ok hu hunit)
    apply Network.reply_eq
    · rw [read_lit,Input.status,ite_eq_right no]; rfl
    · intro i _
      rw [read_lit,Input.value,ite_eq_right no]

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  · intro x y hf
    exact correct {v with index := x 0, x := y}
      ⟨h.shape,h.radix⟩ hf

end Automorphism

end SigabaNeo.Lattices.GPU.Runtime
