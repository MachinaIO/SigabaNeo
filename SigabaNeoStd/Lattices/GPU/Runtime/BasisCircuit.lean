import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.RadixGates
import SigabaNeoStd.Lattices.GPU.Runtime.Basis

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Basis

variable {C : Context}

private def source (v : Input) (x : Bus C) (i : ℕ) : Bus C := fun j ↦
  load x v.s.width ((v.src (j+v.first i)).index*v.s.degree+v.baseAt i)

private theorem sources (v : Input) (x : Bus C) (r : C.Input) (i : ℕ) :
    Mixed.Sources (v.stream i) (Input.stream {v with x := values x r} i) (source v x i) r :=
  ⟨rfl,rfl,rfl,fun _ ↦ read_load ..⟩

/-- One source conversion per group and coefficient. Precompute the
normalized words for weighted mode or the mixed-radix representative
for ordinary conversion, then connect the same pins to every target. -/
private def prepare (v : Input) (x : Bus C) (i : ℕ) :=
  let s := v.stream i
  if v.weighted then ofWord (ports 8 (v.size i) (Mixed.normalized s (source v x i)))
  else Mixed.accumulate s (source v x i) (v.size i)

private def weighted (v : Input) (z : NatWire C) (i k : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | j+1 =>
    let b := (lane 8 z.wire j).clip ((v.q i j).log2+1)
    let neg := (lit (v.q i j)).lt (b.shl 1)
    let mag := mux neg ((lit (v.q i j)).sub b) b
    let term := (mulConst (v.weight i k j) mag).rem (v.p k)
    let delta := term.share (bit neg) fun t f ↦ mux (f.eq (lit 1)) ((lit (v.p k)).sub t) t
    ((weighted v z i k j).add delta).rem (v.p k)

private def evaluate (v : Input) (a : NatWire C) (i k : ℕ) : NatWire C :=
  if v.weighted then weighted v a i k (v.size i)
  else
    let w := (v.stream i).weight (v.size i)
    let neg := ((a.shl 1).lt (lit w)).inv
    let offset := mux ((Flag.lit (decide (v.mode ≠ 0))).and neg) (lit (w*(v.p k-1))) (lit 0)
    (a.add offset).rem (v.p k)

private def retained (v : Input) (x : Bus C) (i : ℕ) : Word C (8*(v.s.width*v.limbs)) :=
  if v.mode = 2 then
    ports v.s.width v.limbs fun k ↦ x ((v.target k).index*v.s.degree+v.baseAt i)
  else .constant _ 0

private def resultWire (v : Input) (a b : NatWire C) (i k : ℕ) :=
  let p := v.p k
  if v.mode = 3 then
    let z := Mixed.decode p ((v.stream i).weight (v.size i)) a
    if v.boolean then bit (z.eq (lit 0)).inv else z
  else
    let product := (mulConst ((v.target k).scale%2^64) (evaluate v a i k)).rem p
    if v.mode = 2 then
      let diff := (((b.rem p).add (lit p)).sub product).rem p
      (mulConst ((v.target k).correction%2^64) diff).rem p
    else product

private def groupWire (v : Input) (x : Bus C) (i : ℕ) :=
  (prepare v x i).wire.share (retained v x i) fun a b ↦
    Word.collectBlocks (fun k ↦ (resultWire v (ofWord a) (lane v.s.width b k) i k).low
      (8*v.width)) v.limbs

variable {D : Context} {v : Input} {i k : ℕ} {a : NatWire D} {s : D.Input}

private theorem weighted_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs)
    (x : Bus C) (r : C.Input) (ha : a.read s = (prepare v x i).read r)
    (hw : v.weighted = true) (j : ℕ) (hj : j ≤ v.size i) :
    (weighted v a i k j).read s = Input.sum {v with x := values x r} i k j := by
  let u := {v with x := values x r}
  induction j with
  | zero => exact read_lit ..
  | succ j ih =>
    let b := (lane 8 a.wire j).clip ((v.q i j).log2+1)
    have eq : b.read s = u.scaledAt i j := by
      rw [prepare,ite_eq_left hw,read_ofWord] at ha
      unfold b
      rw [read_clip,read_lane,show (a.wire.bits s).toNat = _ from ha,ports_at _ _ _ hj,
        (sources v x r i).scaled]
      have lt : u.scaledAt i j < v.q i j := Nat.mod_lt _ (h.q hi hj).1
      have h64 : u.scaledAt i j < 2^64 := lt.trans_le (h.q hi hj).2
      change u.scaledAt i j % 2^64 % 2^((v.q i j).log2+1) = _
      rw [Nat.mod_eq_of_lt h64,Nat.mod_eq_of_lt (lt.trans Nat.lt_log2_self)]
    let neg := (lit (v.q i j)).lt (b.shl 1)
    let mag := mux neg ((lit (v.q i j)).sub b) b
    let t := (mulConst (v.weight i k j) mag).rem (v.p k)
    have hn : neg.test s = u.negated i j := by
      unfold neg
      rw [test_lt,read_lit,read_shl,eq,pow_one,Nat.mul_comm]
      rfl
    have ht : t.read s = u.term i k j := by
      simp only [t,mag,read_rem,read_mulConst,read_mux,hn,read_sub,read_lit,eq]
      rw [Nat.mul_comm]; rfl
    have delta : (t.share (bit neg) fun x f ↦ mux (f.eq (lit 1)) ((lit (v.p k)).sub x) x).read s =
        if u.negated i j then v.p k-u.term i k j else u.term i k j := by
      apply read_share
      intro E e y f hy hf
      rw [read_mux,NatWire.test_eq,hf,read_bit,hn,read_lit,read_sub,read_lit,hy,ht]
      cases u.negated i j <;> rfl
    change _ = u.sum i k (j+1)
    rw [weighted,read_rem,read_add,ih (by omega),delta,Input.sum]
    split
    · have lt : u.term i k j < v.p k := Nat.mod_lt _ (h.p hk).1
      rw [← Nat.add_sub_assoc lt.le]; rfl
    · rw [Nat.add_comm]; rfl

private theorem evaluate_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs)
    (x : Bus C) (r : C.Input) (ha : a.read s = (prepare v x i).read r) :
    (evaluate v a i k).read s = Input.evaluation {v with x := values x r} i k := by
  let u := {v with x := values x r}
  change _ = if v.weighted then u.sum i k (v.size i) else u.exactValue i k
  rw [evaluate]
  split
  · exact weighted_eq h hi hk x r ha ‹_› _ le_rfl
  · rename_i no
    have ok := sources v x r i
    rw [prepare,ite_eq_right no,ok.read_accumulate] at ha
    simp only [read_rem,read_add,read_mux,read_lit,Flag.test_and,Flag.test_lit,Flag.test_inv,
      test_lt,read_shl,pow_one,Nat.mul_comm _ 2,ha,ok.weight,← decide_not,not_lt]
    simp only [Input.exactValue,Mixed.Series.eval,Mixed.Series.fold,Input.seed,mul_ite,
      Nat.mul_zero]
    rfl

private theorem groupWire_eq (h : Valid v) (hi : i < v.work) (x : Bus C) (r : C.Input) :
    (groupWire v x i).bits r = pack v.limbs fun k ↦
      BitVec.ofNat (8*v.width) (Input.result {v with x := values x r} i k) := by
  apply Word.share_eq
  intro D s a b ha hb
  apply block_ext
  intro k hk
  rw [Word.blockAt_collect _ _ _ hk,blockAt_pack _ _ hk,bits_low]
  apply congrArg (BitVec.ofNat _)
  have top : (ofWord a).read s = (prepare v x i).read r := congrArg BitVec.toNat ha
  rw [resultWire]
  split
  · rename_i mode
    have ok := sources v x r i
    conv at top =>
      rhs
      rw [prepare,ite_eq_right (by simp [h.ordinary mode]),ok.read_accumulate]
    let u := {v with x := values x r}
    have decoded : (Mixed.decode (v.p k) ((v.stream i).weight (v.size i)) (ofWord a)).read s =
        u.rounded i k := by
      rw [Mixed.decode_eq,top,ok.weight]
      rfl
    simp only [apply_ite (fun z : NatWire D ↦ z.read s),read_bit,Flag.test_inv,
      NatWire.test_eq,read_lit,decoded,← decide_not,Input.result,mode,ite_true]
    rfl
  · rename_i no
    split
    · rename_i drop
      rw [retained,ite_eq_left drop] at hb
      rw [read_rem,read_mulConst,read_rem,read_sub,read_add,read_rem,read_lane,hb,
        ports_at _ _ _ hk,read_lit,read_rem,read_mulConst,evaluate_eq h hi hk x r top]
      simp only [Input.result,drop,show ¬ (2:ℕ) = 3 by decide,ite_false,ite_true]
      rfl
    · rename_i normal
      rw [read_rem,read_mulConst,evaluate_eq h hi hk x r top]
      simp only [Input.result,ite_eq_right no,ite_eq_right normal]
      rfl

private theorem result_lt (h : Valid v) (raw : Words) (i : ℕ) (hk : k < v.limbs) :
    Input.result {v with x := raw} i k < 2^(8*v.width) := by
  refine lt_of_lt_of_le ?_ (h.target _ hk).2
  have hp := (h.p hk).1
  rw [Input.result]
  split
  · split
    · have := (h.target _ hk).1
      exact lt_of_le_of_lt (Bool.toNat_le _) this
    · exact Nat.mod_lt _ hp
  · split <;> exact Nat.mod_lt _ hp

def operator (v : Input) : Operator 1 where
  name := ⟨"Basis",by decide⟩
  image := basisArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := (Word.collectBlocks (groupWire v x) v.work).share (.constant 0 0) fun bank _ ↦
    reply v.width v.count fun j ↦
      ofWord (cell (8*v.width) v.limbs bank (v.owner j) (v.col j))

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  apply Word.share_eq
  intro D s bank _ hb _
  apply Network.output_eq
  intro j hj
  have hi := h.owner j hj
  have hk : v.col j < v.limbs := Nat.mod_lt _ h.limbs
  rw [read_ofWord,cell_eq (groupWire v x) r hb hi hk,groupWire_eq h hi x r,blockAt_pack _ _ hk,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (result_lt h _ _ hk)]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.mode,h.ordinary,h.length,h.range,h.sources,
        h.srcLimit,h.chunk,h.chunkLimit,h.index,h.limbs,h.width,h.target,h.retained,h.bound⟩ hf

end Basis

end SigabaNeo.Lattices.GPU.Runtime
