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

private def mix (v : Input) (p j k : ℕ) (u y : NatWire C) (side : Bool) : NatWire C :=
  let q := v.q p
  let w := lit (C:=C) (DLog.powMod (v.root p) (v.exponent j k) q)
  let b := if v.inv then y else (y.mul w).rem q
  let d := ((u.add (lit q)).sub b).rem q
  if side then (if v.inv then (d.mul w).rem q else d) else (b.add u).rem q

private theorem mix_eq (v : Input) (p j k : ℕ) (u y : NatWire C) (side : Bool) (r : C.Input) :
    (mix v p j k u y side).read r = v.combine p j k (u.read r) (y.read r) side := by
  simp only [mix,apply_ite (fun t : NatWire C ↦ t.read r),read_rem,read_mul,read_add,read_sub,
    read_lit,DLog.powMod_eq,Input.combine,Input.twist]

private def step (v : Input) (j : ℕ) (z : Word C (8*(v.s.width*v.s.count))) (i : ℕ) :=
  let p := i/v.n
  let l := i%v.n
  let k := butterfly (v.gap j) l
  let atSide := fun b ↦ lane v.s.width z (v.index p (v.pos j k b))
  mix v p j k (atSide false) (atSide true) (second (v.gap j) l)

/-- One shared bus per level, with two fixed sources at each butterfly output. -/
private def stages (v : Input) (x : Bus C) : ℕ → Word C (8*(v.s.width*v.s.count))
  | 0 => ports v.s.width v.s.count fun i ↦ (load x v.s.width i).rem (v.q (i/v.n))
  | j+1 => (stages v x j).share (.constant 0 0) fun z _ ↦
      ports v.s.width v.s.count (step v j z)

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
    change (lane v.s.width (ports v.s.width v.s.count (step v j z)) i).read s =
      u.levels p (j+1) l
    rw [lane_ports _ _ _ hi,step,mix_eq,prev,prev]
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
      if v.inv then (a.mul (lit (v.scale p))).rem (v.q p) else a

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
  simp only [apply_ite (fun t : NatWire D ↦ t.read s),read_rem,read_mul,read_lit,he]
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
