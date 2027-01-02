import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Radix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Fourier

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform Store Runtime.Network

namespace RowSpec
variable (q : RowSpec) {u : Buffers} {C : Context}

/-- Bind each packed vector before the next radix-two or radix-four pass. -/
def tiled (u : Buffers) (t : ℕ) {C : Context} (x : Frame u C) (v : q.Vector C) : q.Vector C :=
  x.share v fun y a ↦
    let b := wires u y
    if _h : t = 0 then
      ports q.w q.n fun i ↦
        let z := lane q.w a i
        if q.inv then q.mul32 b (q.scale32 b z) i else z
    else
      let j := Tile.bits q.inv t
      let data := q.tilePass b (Tile.shift q.n.log2 q.inv t) j (lane q.w a)
      tiled u (t-j) y (ports q.w q.n data)
termination_by t
decreasing_by have := Tile.bits_ok q.inv (show 0 < t by omega); omega

theorem tiled_eq (pow : q.n = 2^q.n.log2) (hw : q.w = 4)
    (t : ℕ) (ht : t ≤ q.n.log2) (x : Frame u C) (v : q.Vector C) (r : C.Input)
    (vals : ℕ → ℕ) (small : Tile.Small vals)
    (data : ∀ i < q.n, extracts q.w (v.bits r) i = vals i)
    (i : ℕ) (hi : i < q.n) :
    extracts q.w ((q.tiled u t x v).bits r) i =
      Tile.run (q.data (view u (x.bits r))) q.n q.inv t vals i := by
  induction t using Nat.strong_induction_on generalizing C vals with
  | ind t ih =>
    rw [tiled]
    let d := q.data (view u (x.bits r))
    apply shared _ _ _ _ (fun z ↦ extracts q.w z i = Tile.run d q.n q.inv t vals i)
    intro D s y a hy ha
    have prev (k : ℕ) (hk : k < q.n) : (lane q.w a k).read s = vals k := by
      rw [read_lane,ha]
      exact data k hk
    rw [Tile.run]
    split
    · rw [ports_extracts _ _ _ hi]
      simp only [apply_ite (fun z : NatWire D ↦ z.read s),mul32_eq,scale32_eq,
        read_wires,hy,prev i hi]
      apply Nat.mod_eq_of_lt (show Tile.finalRow d q.n q.inv vals i < 2^(8*q.w) from ?_)
      rw [hw]
      unfold Tile.finalRow
      split
      · exact Nat.mod_lt _ (by decide : 0 < 2^32)
      · exact small _
    · have h := Tile.bits_ok q.inv (show 0 < t by omega)
      have room := Tile.shift_ok q.inv (show 0 < t by omega) ht
      let j := Tile.bits q.inv t
      let k := Tile.shift q.n.log2 q.inv t
      have bound : t-j < t := by unfold j; omega
      let v' := Tile.pass d q.n q.inv k j vals
      let z := ports q.w q.n (q.tilePass (wires u y) k j (lane q.w a))
      have sm : Tile.Small v' := Tile.pass_small _ _ _ _ _ _
      have e : ∀ l < q.n, extracts q.w (z.bits s) l = v' l := by
        intro l hl
        unfold z
        rw [ports_extracts _ _ _ hl,q.tilePass_eq pow _ _ k j h.1 room _ vals prev _ hl,
          read_wires,hy]
        exact Nat.mod_eq_of_lt (show v' l < 2^(8*q.w) by rw [hw]; exact sm l)
      have he := ih _ bound (by omega) y z s v' sm e
      rw [hy] at he
      exact he

def compact (u : Buffers) (x : Frame u C) : q.Vector C :=
  let b := wires u x
  let a := ports q.w q.n fun i ↦
    if q.inv then (q.coeff b i).clip 32 else q.mul32 b (q.coeff b i) i
  q.tiled u q.n.log2 x a

theorem compact_eq (pow : q.n = 2^q.n.log2) (hw : q.w = 4) (x : Frame u C)
    (r : C.Input) (i : ℕ) (hi : i < q.n) :
    extracts q.w ((q.compact u x).bits r) i =
      Tile.result (q.data (view u (x.bits r))) q.n q.inv i := by
  refine q.tiled_eq pow hw _ le_rfl _ _ _ _ (Tile.initial_small _ _ _) ?_ _ hi
  intro j hj
  rw [ports_extracts _ _ _ hj]
  simp only [apply_ite (fun z : NatWire C ↦ z.read r),read_clip,mul32_eq,coeff_eq,read_wires]
  exact Nat.mod_eq_of_lt (show Tile.initialRow (q.data (view u (x.bits r))) q.n q.inv j <
    2^(8*q.w) by rw [hw]; exact Tile.initial_small ..)

end RowSpec

namespace Ntt

variable {C : Context} {u : Buffers} (q : Fourier)

def desc (i n c : ℕ) : RowSpec :=
  ⟨q.source (c/n) (c%n+i),q.table (c/n),q.modulus (c/n),q.w,q.n,q.inv⟩

def row (u : Buffers) (x : Frame u C) (i n c : ℕ) :=
  let d := desc q i n c
  if q.tiled then d.compact u x else d.ordinary u x

theorem row_eq (h : q.s.Valid) (x : Frame u C) (r : C.Input) (i n c j : ℕ) (hj : j < q.n) :
    extracts q.w ((row q u x i n c).bits r) j =
      q.compute (q.job i n (view u (x.bits r)) c) j := by
  have pow : q.n = 2^q.n.log2 := by
    obtain ⟨d,_,hd⟩ := h.degree
    unfold Fourier.n
    rw [hd,Nat.log2_two_pow]
  unfold row Fourier.compute
  dsimp only
  split
  · rename_i ht
    exact (desc q i n c).compact_eq pow ht.1 x r j hj
  · exact (desc q i n c).ordinary_eq pow x r j hj

def chunk (u : Buffers) (h : q.s.Valid) (i n : ℕ) : Kernel u (q.execute u i n) where
  gates _ x := route u q.w q.n (1*n*q.count) (fun c ↦ q.target (c/n) (c%n+i))
    (fun _ ↦ q.n) x (row q u x i n)
  correct _ x r := by
    refine route_eq _ _ _ _ _ (fun c ↦ q.compute (q.job i n (view u (x.bits r)) c)) ?_
    exact fun c _ j hj ↦ row_eq q h x r i n c j hj

def transform (u : Buffers) (h : q.s.Valid) : Kernel u (q.apply u) :=
  Pass.chunks _ _ (chunk q u h)

end Ntt

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
