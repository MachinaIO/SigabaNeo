import SigabaNeoStd.Lattices.GPU.Runtime.GaussianAccept

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp

def Input.done (v : Input) (L : PtxHeapLayout 0 1) (i x : ℕ) :=
  point 983 ((62,x)::v.regs L i)

def outcome (v : Input) (L : PtxHeapLayout 0 1) (i j x : ℕ) (r : Draw) :=
  if !r.ok || decide (r.value=0) then rejected v L i j r.cur r.ok else v.done L i x

theorem signed_eq (hx : x < B) (z : Bool) :
    IntOp.choose (neg64 x) x (bit z) = Input.signed x z := by
  rw [choose_eq,Input.signed]
  split
  · by_cases e : x = 0
    · rw [e];rfl
    rw [neg64_eq hx (Nat.pos_of_ne_zero e),Nat.mod_eq_of_lt (by omega)]
  · rfl

theorem conclude (d : Device v.call P L code) (i j : ℕ) (hx : x < B) (z : Bool) (b : r.value < 2) :
    Through P t R W M (expEnd v L i j x z r) M (outcome v L i j (Input.signed x z) r) := by
  have cmp : IntOp.taken (either (dead r.ok.toNat) (zero16 r.value)) =
      (!r.ok || decide (r.value=0)) := by
    rw [dead_eq,zero16_eq b,either_eq,taken_bit]
  rw [outcome];split
  · rename_i stop
    have take := congrArg some (cmp.trans stop)
    refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
    exact path%[4,take,rfl,rfl,kept% 31]
  · rename_i pass
    have take := congrArg some (cmp.trans (Bool.eq_false_iff.mpr pass))
    have value := congrArg some (signed_eq hx z)
    refine through (path:=.block 4 [] (.branch false (.branch true (.block 2 [] (.branch true
      .stop))))) (d.code t) ?_
    exact path%[4,take,rfl,2,rfl,rfl,rfl,value,kept% 25]

theorem candidateRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (k : Draw) (ok : k.cur.Valid v.words)
    (b : k.value ≤ 2^(63-v.scale)) :
    let x := v.magnitude i k
    let z := v.read i x.cur 1
    Through P t R W M (signStart v L i j k.value x) M
      (outcome v L i j (Input.signed x.value (decide (z.value ≠ 0))) (v.candidate i k)) := by
  let x := v.magnitude i k
  let z := v.read i x.cur 1
  let neg := decide (z.value ≠ 0)
  let live := x.ok && z.ok
  obtain ⟨valid,hx⟩ := magnitude_ok h i ok b
  have u := read_ok v i valid (by decide : 1 ≤ 64)
  have bz : z.value < B := u.2.2.2.2.trans (by decide)
  have start : Through P t R W M (signStart v L i j k.value x) M
      (oneEnd v L i j (.sign k.value x.value) x.ok z) :=
    oneRun h d hi access j (.sign k.value x.value) valid x.ok
  refine (start.chain (checkOutside d i j k.value hx x.ok z bz)).chain ?_
  rw [Input.candidate]
  by_cases outside : Input.outside x.value neg = true
  · simp only [x,neg,z] at outside
    simp only [x,z,outside,ite_true,Bool.true_or,outcome,decide_true,Bool.or_true]
    exact fun s e => ⟨s,Segment.refl,e⟩
  rw [ite_eq_right outside]
  refine (rangeRun h d access i j k.value hx neg z.cur live).chain ?_
  have no := Bool.eq_false_iff.mpr outside
  change Through P t R W M _ M (outcome v L i j (Input.signed x.value neg)
    (if Input.outside x.value neg || v.far x.value || !live then ⟨0,z.cur,live⟩
     else v.accept i x.value k.value z.cur))
  rw [no,Bool.false_or]
  split
  · simp only [outcome,decide_true,Bool.or_true,ite_true]
    exact fun s e => ⟨s,Segment.refl,e⟩
  · have l : k.value ≤ 2^63 := b.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    exact (acceptRun h d hi access j hx neg u.1 l).chain
      (conclude d i j hx neg (acceptBit v i x.value k.value z.cur))

theorem attemptRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words) :
    Through P t R W M (attemptStart v L i j c) M
      (outcome v L i j (v.proposed i c) (v.attempt i c)) := by
  refine (enterAttempt h d i j c).chain ?_
  obtain ⟨valid,limit⟩ := length_ok h i ok
  rw [Input.attempt,Input.proposed]
  split
  · rename_i box
    have k : v.lengthDraw i c = ⟨1,c,true⟩ := by rw [Input.lengthDraw,ite_eq_left box]
    have b : (v.lengthDraw i c).value ≤ 2^(63-v.scale) := by
      rw [k];exact Nat.one_le_pow _ _ (by decide)
    rw [ite_eq_right (Nat.not_lt.mpr b)]
    refine Through.chain ?_ (candidateRun h d hi access j _ valid b)
    rw [Input.magnitude,ite_eq_left box,k]
    exact boxRun h d hi access j ok
  · rename_i geo
    have first : Through P t R W M (unitStart v L i j .geo 0 c) M
        (lengthEnd v L i j (v.lengthDraw i c)) := by
      rw [Input.lengthDraw,ite_eq_right geo]
      exact geoRun h d hi access j ok (by have := h.budget ok;omega) (Nat.lt_succ_self _)
    refine (first.chain (lengthTest h d i j _ limit)).chain ?_
    split
    · simp only [outcome,decide_true,Bool.or_true,ite_true]
      exact fun s e => ⟨s,Segment.refl,e⟩
    · rename_i fit
      have b := Nat.le_of_not_gt fit
      exact (magRun h d hi access j _ valid b geo).chain (candidateRun h d hi access j _ valid b)

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
