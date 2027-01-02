import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.Automorphism
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Circuit.Unsigned.Fields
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

/-- All polynomials and limbs use the same source and sign at position j.
The control bank has N records, independent of the number of polynomials. -/
private def control (v : Input) (k b : NatWire C) (j : ℕ) :=
  let n := v.s.degree
  if v.eval then
    let e := (mulConst (2*BitReverse.rev n j+1) k).rem v.s.period
    (Word.constant 1 1).cat ((e.shr 1).low 64)
  else
    ((mulConst j b).rem n).wire.share k.wire fun a t ↦
      let target := ((ofWord a).mul (ofWord t)).rem v.s.period
      ((bit (target.lt (lit n))).low 1).cat ((ofWord a).low 64)

private def result (v : Input) (a : Word C 65) (z : Bus C) (i : ℕ) :=
  let n := v.s.degree
  let j := ofWord (Word.lower 1 64 a)
  if v.eval then
    gather n (8*v.s.width) j fun t ↦ z (v.s.position i (BitReverse.rev n t))
  else
    let x := gather n (8*v.s.width) j fun t ↦ z (i/n*n+t)
    let q := v.s.q i
    applySign (Word.upper 1 64 a).asFlag (x.rem q) q

private theorem result_eq (v : Input) (h : Valid v) (k b : NatWire C)
    (r : C.Input) (hk : k.read r = v.k%v.s.period) (hb : b.read r = candidate v)
    {D : Context} (s : D.Input) (a : Word D 65) (z : Bus D)
    (hz : ∀ i < v.s.count, (z i).read s = v.s.atWord v.x i)
    (ok : v.gcd = 1) (i : ℕ) (hi : i < v.s.count)
    (ha : a.bits s = (control v k b (v.s.j i)).bits r) :
    (result v a z i).read s = v.word (v.undo i) := by
  rw [result,Input.word]
  split
  · rename_i yes
    have e : v.undo i = i := by rw [Input.undo,ite_eq_left yes]
    simp only [control,yes,ite_true,Word.bits_cat,Word.bits_constant,bits_low,read_shr,pow_one,
      read_rem,read_mulConst,hk,Nat.mul_mod_mod] at ha
    have idx := Word.scalar (Word.split_bits ha).2 ((half_lt h i).trans h.shape.small.2.2.1)
    rw [e,read_gather,idx,ite_eq_left (half_lt h i),← Input.src,hz _ (h.src hi yes)]
    exact Nat.mod_mod ..
  · rename_i no
    have back := undo_eq h ok (Bool.eq_false_iff.mpr no) i
    let j := v.s.j i*candidate v%v.s.degree
    have lt : j < v.s.degree := Nat.mod_lt _ h.shape.degree
    have hj : v.s.j (v.undo i) = j := by rw [Shape.j,back,packedMod _ lt]
    have hq : v.s.q (v.undo i) = v.s.q i := by rw [Shape.q,Shape.limb,back,packedDiv _ lt]; rfl
    have hu := (h.permutation ok).2.bound _ hi
    have eq : a.bits s = BitVec.ofNat 1 (decide (j*v.k%v.s.period < v.s.degree)).toNat ++
        BitVec.ofNat 64 j := by
      rw [ha,control,ite_eq_right no]
      apply Word.share_eq
      intro E t x y hx hy
      have hj' : (ofWord x).read t = j := by
        rw [read_ofWord,hx]
        change ((mulConst (v.s.j i) b).rem _).read r = _
        rw [read_rem,read_mulConst,hb]
      have hk' : (ofWord y).read t = v.k%v.s.period := by rw [read_ofWord,hy]; exact hk
      rw [Word.bits_cat,bits_low,read_bit,test_lt,read_rem,read_mul,hj',hk',read_lit,
        Nat.mul_mod_mod,bits_low,hj']
    obtain ⟨sign,word⟩ := Word.split_bits (m:=1) (n:=64) eq
    rw [read_applySign,Word.asFlag_eq sign,read_rem,read_gather,
      Word.scalar word (lt.trans h.shape.small.2.2.1),ite_eq_left lt,← back,hz _ hu]
    simp only [decide_eq_true_eq,Shape.residue,Input.target,hj,hq,Shape.atWord,Shape.matrix,
      Buffer.get,Nat.mod_mod]

def operator (v : Input) : Operator 2 where
  name := ⟨"RingAutomorphism",by decide⟩
  image := ringAutomorphismArt
  apply x y :=
    let u := {v with index := x 0, x := y}
    ⟨u.call,u.value,u.status⟩
  gates x y :=
    let k := (Network.load x 8 0).rem v.s.period
    k.wire.share (ports v.s.width v.s.count y) fun m data ↦
      let inv := power (ofWord m) (v.s.period.totient-1) v.s.period
      m.shareThree inv.wire data fun a l z ↦
        let idx := ofWord a
        let back := ofWord l
        Word.choose (((idx.mul back).rem v.s.period).eq (lit (1%v.s.period)))
          ((Word.collectBlocks (control v idx back) v.s.degree).share z fun routes xs ↦
            reply v.s.width v.s.count fun i ↦
              result v (routes.slice (65*v.s.j i) 65) (lane v.s.width xs) i)
          (reply v.s.width v.s.count (fun _ ↦ lit 0) (lit 2))

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  let u := {v with index := values x r 0, x := values y r}
  have hu : Valid u := ⟨h.shape,h.radix⟩
  apply Word.share_eq
  intro F f m data hm dataEq
  have e : (ofWord m).read f = u.k%u.s.period := by
    rw [read_ofWord,hm]
    change ((Network.load x 8 0).rem v.s.period).read r = _
    rw [read_rem,read_load]
    rfl
  apply Word.shareThree_eq
  intro D s a l z ha hl hz
  have hk : (ofWord a).read s = u.k%v.s.period := by rw [read_ofWord,ha]; exact e
  have hb : (ofWord l).read s = candidate u := by
    rw [read_ofWord,hl]
    change (power (ofWord m) _ u.s.period).read f = _
    rw [power_eq,e,← Nat.pow_mod]
    rfl
  dsimp only
  erw [Word.bits_choose]
  simp only [NatWire.test_eq,read_rem,read_mul,hk,hb,read_lit,decide_eq_true_eq,Nat.mod_mul_mod]
  change (if u.k * candidate u % u.s.period = 1%u.s.period then _ else _) =
    ReplyCodec.join (u.s.width*u.s.count) (.single u.status (u.call.output u.value).encode)
  by_cases ok : u.k * candidate u % u.s.period = 1%u.s.period
  · erw [ite_eq_left ok]
    have hunit : u.gcd = 1 := Nat.coprime_of_mul_modEq_one (candidate u) ok
    rw [Input.status,ite_eq_left hunit]
    apply Word.share_eq
    intro E t routes xs hr hx
    apply Network.output_eq
    intro i hi
    rw [Input.value,ite_eq_left hunit]
    refine result_eq u hu _ _ s hk hb t _ _ ?_ hunit i hi ?_
    · intro j hj
      rw [read_lane,hx,hz,dataEq,ports_at _ _ _ hj]
      rfl
    · rw [Word.bits_slice,hr]
      exact Word.blockAt_collect _ _ _ (h.shape.j i)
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
