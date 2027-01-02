import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.Ntt
import SigabaNeoStd.Crypto.DLog

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace Ntt

open SigabaNeo.Lattices.NTT
variable {C : Context}

/-- A forward butterfly uses the same twisted right operand at both
outputs. Build that word once in its original slot. The inverse uses
the twist only on the difference. -/
private def twist (v : Input) (p j k : ℕ) (a : NatWire C) :=
  let q := v.q p
  (mulConst (DLog.powMod (v.root p) (v.exponent j k) q) a).rem q

private theorem twist_eq (v : Input) (p j k : ℕ) (a : NatWire C) (r : C.Input) :
    (twist v p j k a).read r = a.read r * v.twist p j k % v.q p := by
  rw [twist,read_rem,read_mulConst,DLog.powMod_eq,Nat.mul_comm]
  rfl

private def prepare (v : Input) (j : ℕ) (z : Word C (8*(v.s.width*v.s.count))) (i : ℕ) :=
  let p := i/v.n
  let l := i%v.n
  let a := (lane v.s.width z i).clip (residueBits (v.q p))
  if second (v.gap j) l && !v.inv then twist v p j (butterfly (v.gap j) l) a else a

private def step (v : Input) (j : ℕ) (z : Word C (8*(v.s.width*v.s.count))) (i : ℕ) :=
  let p := i/v.n
  let l := i%v.n
  let k := butterfly (v.gap j) l
  let q := v.q p
  let atSide := fun b ↦ (lane v.s.width z (v.index p (v.pos j k b))).clip (residueBits q)
  let a := atSide false
  let b := atSide true
  let d := ((a.add (lit q)).sub b).rem q
  if second (v.gap j) l then (if v.inv then twist v p j k d else d) else (b.add a).rem q

private def layer (v : Input) (j : ℕ) (z : Word C (8*(v.s.width*v.s.count))) :=
  (ports v.s.width v.s.count (prepare v j z)).share (.constant 0 0) fun t _ ↦
    ports v.s.width v.s.count (step v j t)

private theorem layer_eq (v : Input) (h : Valid v) (j i : ℕ) (z : Word C (8*(v.s.width*v.s.count)))
    (r : C.Input) (hj : j < v.n.log2) (hi : i < v.s.count) (f : Bool → ℕ)
    (ok : ∀ b, f b < v.q (i/v.n))
    (prev : ∀ b, (lane v.s.width z (v.index (i/v.n)
      (v.pos j (butterfly (v.gap j) (i%v.n)) b))).read r = f b) :
    (lane v.s.width (layer v j z) i).read r = v.combine (i/v.n) j
      (butterfly (v.gap j) (i%v.n)) (f false) (f true) (second (v.gap j) (i%v.n)) %
        2^(8*v.s.width) := by
  let p := i/v.n
  let k := butterfly (v.gap j) (i%v.n)
  have hp : p < v.rows := Coord.unpack (v.count ▸ hi) h.shape.degree
  have pair := h.split hj
  let s : (C.extend (8*(v.s.width*v.s.count)) 0).Input :=
    (((ports v.s.width v.s.count (prepare v j z)).bits r,0),r)
  let t := Word.first C (8*(v.s.width*v.s.count)) 0
  have atSide (b : Bool) :
      ((lane v.s.width t (v.index p (v.pos j k b))).clip (residueBits (v.q p))).read s =
        if b && !v.inv then f b * v.twist p j k % v.q p else f b := by
    have hpos : v.pos j k b < v.n :=
      pair.inside (pair.owner_lt (Nat.mod_lt _ h.shape.degree)) b
    have bound : (if b && !v.inv then f b * v.twist p j k % v.q p else f b) < v.q p := by
      split
      · exact Nat.mod_lt _ (h.modulus p).1
      · exact ok b
    rw [read_clip,read_lane,show t.bits s = (ports v.s.width v.s.count (prepare v j z)).bits r
      from rfl,ports_at _ _ _ (h.index hp hpos)]
    have a : (prepare v j z (v.index p (v.pos j k b))).read r =
        if b && !v.inv then f b * v.twist p j k % v.q p else f b := by
      have pre : (lane v.s.width z (v.index p (v.pos j k b))).read r = f b := prev b
      have div : v.index p (v.pos j k b) / v.n = p := Coord.packedDiv p hpos
      have rem : v.index p (v.pos j k b) % v.n = v.pos j k b := Coord.packedMod p hpos
      have owner : butterfly (v.gap j) (v.pos j k b) = k := Pairing.owner pair.pos _ _
      have side : second (v.gap j) (v.pos j k b) = b := Pairing.side pair.pos _ _
      rw [prepare,div,rem,owner,side]
      split <;> simp only [twist_eq,read_clip,pre,Nat.mod_eq_of_lt (fitsResidue (q:=v.q p) (ok b))]
    rw [a,Nat.mod_eq_of_lt (bound.trans_le (h.q _).2),Nat.mod_eq_of_lt (fitsResidue bound)]
  change (lane v.s.width (ports v.s.width v.s.count (step v j t)) i).read s = _
  rw [lane_ports _ _ _ hi]
  dsimp only [p,k] at atSide
  rw [step]
  dsimp only
  simp only [apply_ite (fun a : NatWire (C.extend (8*(v.s.width*v.s.count)) 0) ↦ a.read s),
    twist_eq,read_rem,read_add,read_sub,read_lit,atSide,Input.combine,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false]
  cases v.inv <;> rfl

private def stages (v : Input) (x : Bus C) : ℕ → Word C (8*(v.s.width*v.s.count))
  | 0 => ports v.s.width v.s.count fun i ↦ (load x v.s.width i).rem (v.q (i/v.n))
  | j+1 => (stages v x j).share (.constant 0 0) fun z _ ↦
      layer v j z

private theorem stages_eq (v : Input) (x : Bus C) (r : C.Input) (h : Valid v)
    {j : ℕ} (hj : j ≤ v.n.log2) {i : ℕ} (hi : i < v.s.count) :
    (lane v.s.width (stages v x j) i).read r =
      (Input.levels {v with x := values x r} (i/v.n) j (i%v.n)) := by
  let u := {v with x := values x r}
  have hu : Valid u := ⟨h.shape,h.power⟩
  have bound (j : ℕ) : u.levels (i/v.n) j (i%v.n) < 2^(8*v.s.width) :=
    (levels_lt hu ..).trans_le (hu.q _).2
  induction j generalizing i with
  | zero =>
    rw [stages,lane_ports _ _ _ hi,read_rem,read_load]
    have e : u.index (i/v.n) (i%v.n) = i := Nat.div_add_mod' i v.n
    change _ = u.s.atWord u.x (u.index (i/v.n) (i%v.n)) % u.q (i/v.n)
    rw [e]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (h.modulus (i/v.n)).1).trans_le (h.q _).2)
  | succ j ih =>
    let p := i/v.n
    let l := i%v.n
    let k := butterfly (v.gap j) l
    have hp : p < v.rows := Coord.unpack (v.count ▸ hi) h.shape.degree
    have pair := h.split (show j < v.n.log2 from hj)
    have inside (b : Bool) : v.pos j k b < v.n :=
      pair.inside (pair.owner_lt (Nat.mod_lt _ h.shape.degree)) b
    let a := stages v x j
    let s : (C.extend (8*(v.s.width*v.s.count)) 0).Input :=
      ((a.bits r,(Word.constant (C:=C) 0 0).bits r),r)
    let z := Word.first C (8*(v.s.width*v.s.count)) 0
    have prev (b : Bool) :
        (lane v.s.width z (v.index p (v.pos j k b))).read s = u.levels p j (v.pos j k b) := by
      have e := ih (Nat.le_of_succ_le hj) (h.index hp (inside b))
        (fun t ↦ (levels_lt hu ..).trans_le (hu.q _).2)
      rw [Input.index,Coord.packedMod p (inside b),Coord.packedDiv p (inside b)] at e
      exact e
    change (lane v.s.width (layer v j z) i).read s = u.levels p (j+1) l
    rw [layer_eq v h j i z s hj hi (fun b ↦ u.levels p j (v.pos j k b))
      (fun _ ↦ levels_lt hu ..) prev]
    exact Nat.mod_eq_of_lt (bound (j+1))

def operator (v : Input) : Operator 1 where
  name := ⟨"Ntt",by decide⟩
  image := nttArt
  apply x _ :=
    let u := {v with x := x}
    ⟨u.call,u.value,0⟩
  gates x _ := (stages v x v.n.log2).share (.constant 0 0) fun z _ ↦
    reply v.s.width v.s.count fun i ↦
      let a := lane v.s.width z i
      let p := i/v.n
      if v.inv then (mulConst (v.scale p) (a.clip (residueBits (v.q p)))).rem (v.q p) else a

theorem computes (v : Input) (h : Valid v) : (operator v).Computes := by
  intro C x y r
  apply Word.share_eq
  intro D s z _ hz _
  apply Network.output_eq
  intro i hi
  have he := stages_eq v x r h (le_refl v.n.log2) (i:=i) hi
  have hz' : (lane v.s.width z i).read s = (lane v.s.width (stages v x v.n.log2) i).read r := by
    rw [read_lane,read_lane,hz]
  rw [← hz'] at he
  have fit := fitsResidue (q:=v.q (i/v.n)) (levels_lt (v:={v with x := values x r}) ⟨h.shape,h.power⟩
    (i/v.n) v.n.log2 (i%v.n))
  simp only [apply_ite (fun t : NatWire D ↦ t.read s),read_rem,read_mulConst,read_clip,he]
  rw [Nat.mod_eq_of_lt fit,Nat.mul_comm (v.scale _)]
  rfl

theorem kernel_correct (v : Input) (h : Valid v) (fit : v.call.Fits) :
    (operator v).kernel.Correct (operator v).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v h)
  · intro x y; rfl
  · intro x y hf
    exact correct {v with x := x}
      ⟨h.shape,h.power⟩ hf

end Ntt

end SigabaNeo.Lattices.GPU.Runtime
