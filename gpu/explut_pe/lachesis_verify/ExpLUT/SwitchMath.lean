import ExpLUT.DecoderSuccess
import ExpLUT.NTT

/-! One 16-point tower of the production automorphism. Each radix-two
stage is a function on indices. The inputs and all intermediate values
are canonical residues. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Switch

structure Tower where
  q : Nat
  root : Nat
  scale : Nat
  k : Nat
  x : Nat → Nat

def Tower.Good (t : Tower) :=
  0 < t.q ∧ 2*t.q < B ∧ t.scale < t.q ∧ t.k < 32 ∧ ∀ i < 16, t.x i < t.q

def width (inv : Bool) (s : Nat) := if inv then 2^s else 2^(3-s)

def exponent (inv : Bool) (s i : Nat) :=
  let h := width inv s
  let e := i % h * (16/h)
  if inv then (32-e)%32 else e

def Tower.weight (t : Tower) (j : Nat) :=
  if j = 32 then t.scale else t.root^j % t.q

def Tower.pre (t : Tower) (j : Nat) := t.weight j * B / t.q

def Tower.layer (t : Tower) (inv : Bool) (x : Nat → Nat) : Nat → Nat → Nat
  | 0 => x
  | s+1 => fun i =>
    let h := width inv s
    let j := if i%(2*h) < h then i else i-h
    let u := t.layer inv x s
    let z := nttPair inv (u j) (u (j+h)) (t.weight (exponent inv s j)) t.q
    if i%(2*h) < h then z.1 else z.2

def Tower.twist (t : Tower) (i : Nat) := t.x i * t.weight i % t.q

def Tower.forward (t : Tower) := t.layer false t.twist 4

def Tower.permute (t : Tower) (i : Nat) := t.forward (sourceSlot i 16 t.k)

def Tower.level (t : Tower) (inv : Bool) (s : Nat) :=
  t.layer inv (if inv then t.permute else t.twist) s

def Tower.scaled (t : Tower) (i : Nat) := t.level true 4 i * t.scale % t.q

def Tower.aut (t : Tower) (i : Nat) := t.scaled i * t.weight ((32-i)%32) % t.q

variable {t : Tower}

private theorem layer_lt (ok : t.Good) (inv : Bool) (x : Nat → Nat)
    (hx : ∀ i, x i < t.q) (s i : Nat) : t.layer inv x s i < t.q := by
  cases s with
  | zero => exact hx _
  | succ s =>
    cases inv <;> simp only [Tower.layer,nttPair,Bool.false_eq_true,ite_false,ite_true] <;>
      split <;> exact Nat.mod_lt _ ok.1

private theorem weight_lt (ok : t.Good) (i : Nat) : t.weight i < t.q := by
  unfold Tower.weight
  split
  · exact ok.2.2.1
  · exact Nat.mod_lt _ ok.1

private theorem lev_lt (ok : t.Good) (inv : Bool) (s i : Nat) : t.level inv s i < t.q := by
  apply layer_lt ok
  intro j
  split
  · exact layer_lt ok false t.twist (fun _ => Nat.mod_lt _ ok.1) _ _
  · exact Nat.mod_lt _ ok.1

private theorem pairValues (inv : Bool) (s i : Nat) (low : i%(2*width inv s) < width inv s) :
    (t.level inv (s+1) i,t.level inv (s+1) (i+width inv s)) =
      nttPair inv (t.level inv s i) (t.level inv s (i+width inv s))
        (t.weight (exponent inv s i)) t.q := by
  let h := width inv s
  have big : ¬ (i+h)%(2*h) < h := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show h < 2*h by unfold h; omega),
      Nat.mod_eq_of_lt (show i%(2*h)+h < 2*h by unfold h; omega)]
    omega
  simp only [Tower.level,Tower.layer,h] at *
  simp only [low,big,ite_true,ite_false,Nat.add_sub_cancel,Prod.mk.eta]

end Switch
open Switch

theorem switch_bounds {t : Tower} (ok : t.Good) :
    (∀ j, t.weight j < t.q ∧ t.pre j < B) ∧
    (∀ inv s i, t.level inv s i < t.q) ∧
    (∀ i, t.scaled i < t.q ∧ t.aut i < t.q) := by
  refine ⟨fun j => ⟨weight_lt ok j,?_⟩,lev_lt ok,fun _ =>
    ⟨Nat.mod_lt _ ok.1,Nat.mod_lt _ ok.1⟩⟩
  rw [Tower.pre,Nat.div_lt_iff_lt_mul ok.1,Nat.mul_comm B]
  exact Nat.mul_lt_mul_of_pos_right (weight_lt ok j) (by decide)

#print axioms switch_bounds

theorem switch_butterfly {t : Tower} (ok : t.Good) (inv : Bool) (s i : Nat)
    (low : i%(2*width inv s) < width inv s) :
    let x := t.level inv s i
    let y := t.level inv s (i+width inv s)
    let j := exponent inv s i
    let w := t.weight j
    let pre := t.pre j
    let z := shoup y w pre t.q
    (if inv then (sum x z t.q, diff x z t.q)
     else (sum x y t.q, shoup (diff x y t.q) w pre t.q)) =
      (t.level inv (s+1) i,t.level inv (s+1) (i+width inv s)) := by
  dsimp only
  rw [pairValues inv s i low]
  have hq := ok.2.1
  have hx := lev_lt ok inv s i
  have hy := lev_lt ok inv s (i+width inv s)
  have hw := weight_lt ok (exponent inv s i)
  unfold Tower.pre
  cases inv
  · simp only [Bool.false_eq_true,ite_false,nttPair]
    rw [sum_eq hx hy hq,diff_eq hx hy hq,shoup_eq (Nat.mod_lt _ ok.1) hw hq]
  · simp only [ite_true,nttPair]
    rw [shoup_eq hy hw hq,sum_eq hx (Nat.mod_lt _ ok.1) hq,diff_eq hx (Nat.mod_lt _ ok.1) hq]

#print axioms switch_butterfly
end ExpLUT
