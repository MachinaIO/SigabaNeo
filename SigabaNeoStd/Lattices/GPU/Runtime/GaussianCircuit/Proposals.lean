import SigabaNeoStd.Lattices.GPU.Runtime.SampleOutput
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Candidate

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i : ℕ} {t : TapeWord C v.words}
  {k : Draw} {c : Cursor}

private def candidateGates (v : Input) (t : TapeWord C v.words) (k : Fetch C) :=
  (magnitudeGates v t k).shareThree t (k.value.low 64) fun x y a ↦
    withSign v y (ofWord a) (fetch x)

private def signedValue (v : Input) (i : ℕ) (k : Draw) :=
  let x := v.magnitude i k
  Input.signed x.value (decide ((v.read i x.cur 1).value ≠ 0))

private theorem candidate_eq (h : Valid v) (tape : TapeOk v i t r) (a : Fetch C)
    (ha : a.view r = k) (fit : FitsDraw v k) (b : k.value ≤ 2^(63-v.scale)) :
    (candidateGates v t a).bits r = pairBits (v.candidate i k) (signedValue v i k) := by
  have lim := b.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 63 v.scale))
  have x := magnitude_ok h i fit.1 b
  have z := magnitude_eq h tape a ha fit
  have ev : a.value.read r = k.value := congrArg Draw.value ha
  apply Word.shareThree_eq
  intro E s m y w hm hy hw
  rw [bits_low,ev] at hw
  have e := fetch_eq h (d:=v.magnitude i k) ⟨x.1,x.2.trans (by decide)⟩ (hm.trans z)
  exact withSign_eq (k:=k) h (tape.copy hy) _ _ (Word.scalar hw (by omega)) e lim x.1 x.2

def attemptGates (v : Input) (t : TapeWord C v.words) (p : Position C) : Word C pairWidth :=
  (sampleLength v t p).share t fun z y ↦
    let a := fetch z
    Word.choose ((lit (2^(63-v.scale))).lt a.value)
      ((Fetch.pack {a with value := lit 0}).cat (.constant 64 0))
      (candidateGates v y a)

private def proposal (v : Input) (i : ℕ) (c : Cursor) :=
  if 2^(63-v.scale) < (v.lengthDraw i c).value then 0 else v.proposed i c

theorem attempt_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) :
    (attemptGates v t p).bits r =
      pairBits (v.attempt i (p.view r)) (proposal v i (p.view r)) := by
  have e := sampleLength_eq h tape p ok
  have fit := fits_length h i ok
  apply Word.share_eq
  intro E s z y hz hy
  have he := fetch_eq h fit (hz.trans e)
  have val : (fetch z).value.read s = (v.lengthDraw i (p.view r)).value :=
    congrArg Draw.value he
  simp only [Word.bits_choose,test_lt,read_lit,val,decide_eq_true_eq,Input.attempt,proposal]
  split
  · rw [Word.bits_cat,Fetch.pack_eq,Word.bits_constant,Fetch.view,read_lit]
    have hc : (fetch z).cur.view s = (v.lengthDraw i (p.view r)).cur := congrArg Draw.cur he
    have hf : (fetch z).ok.test s = (v.lengthDraw i (p.view r)).ok := congrArg Draw.ok he
    rw [hc,hf];rfl
  · exact candidate_eq h (tape.copy hy) _ he fit (Nat.le_of_not_gt ‹_›)

theorem attempt_fits (h : Valid v) (i : ℕ) (ok : c.Valid v.words) :
    FitsDraw v (v.attempt i c) := by
  refine ⟨attempt_valid h i ok,?_⟩
  rw [Input.attempt]
  split
  · exact (by decide : 0 < D)
  · rw [Input.candidate]
    split
    · exact (by decide : 0 < D)
    · exact (acceptBit ..).trans (by decide)

def sampleCode (x : Option ℕ) := packed (x.getD 0) x.isNone

/-- All trials have fixed wiring. Only the rejection branch references
the next trial. No suffix of the computation is duplicated. -/
def proposals (v : Input) :
    ℕ → {C : Context} → TapeWord C v.words → Position C → Word C 65
  | 0, _, _, _ => .constant 65 B
  | f+1, _, t, p =>
    (attemptGates v t p).share t fun z y ↦
      let d := fetch (Word.upper drawWidth 64 z)
      let answer := Word.lower drawWidth 64 z
      Word.choose d.ok.inv (.constant 65 B)
        (Word.choose (d.value.eq (lit 0)) (proposals v f y d.cur) (answer.slice 0 65))

theorem proposals_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C)
    (ok : (p.view r).Valid v.words) (f : ℕ) :
    (proposals v f t p).bits r = BitVec.ofNat 65 (sampleCode (v.loop i (p.view r) f)) := by
  induction f generalizing C with
  | zero => rw [proposals,Word.bits_constant,Input.loop];rfl
  | succ f ih =>
    rw [proposals]
    apply Word.share_eq
    intro E s z y hz hy
    have a := hz.trans (attempt_eq h tape p ok)
    obtain ⟨hd,ha⟩ := Word.split_bits (m:=drawWidth) (n:=64) a
    have fit := attempt_fits h i ok
    have d := fetch_eq h fit hd
    let q := fetch (Word.upper drawWidth 64 z)
    let test := v.attempt i (p.view r)
    have success : q.ok.test s = test.ok := congrArg Draw.ok d
    have val : q.value.read s = test.value := congrArg Draw.value d
    have cur : q.cur.view s = test.cur := congrArg Draw.cur d
    have next := ih (tape.copy hy) q.cur (by rw [cur]; exact fit.1)
    rw [cur] at next
    change (Word.choose q.ok.inv _ (Word.choose (q.value.eq _) _ _)).bits s = _
    simp only [Word.bits_choose,Flag.test_inv,success,NatWire.test_eq,val,read_lit,
      decide_eq_true_eq,Word.bits_constant,Input.loop]
    split
    · rfl
    · split
      · exact next
      · rename_i nz
        have no : ¬2^(63-v.scale) < (v.lengthDraw i (p.view r)).value := by
          intro big
          apply nz
          change (v.attempt i (p.view r)).value = 0
          rw [Input.attempt,ite_eq_left big]
        have l := attempt_ok h i ok nz
        rw [Word.bits_slice,ha,proposal,ite_eq_right no]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt l,BitVec.toNat_ofNat]
        rfl

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
