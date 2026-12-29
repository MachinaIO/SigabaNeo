import PE.ExpLUT.Direct.FieldState

/-! The parser registers and their shared NAND update. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Frames
open FieldSpec

variable {j w i : Nat} {s : State} {x : Bus} {b go : Bool}

structure Registers (w : Nat) (x : Bus) (s : State) : Prop where
  data : x 0 = s.p.d
  opened : x 1 = s.p.o
  count : Holds x 2 w s.p.t
  first : Holds x (2+w) w s.first
  last : Holds x (2+2*w) w s.last

def tag (s : State) (go : Bool) := go && !s.p.d
def close (s : State) (go b : Bool) := tag s go && !b

structure Prepared (w : Nat) (x : Bus) (s : State) (go b : Bool) (i : Nat) : Prop where
  close : x 0 = Frames.close s go b
  tag : x 1 = Frames.tag s go
  go : x 2 = go
  data : x 3 = s.p.d
  opened : x 4 = s.p.o
  count : Holds x 5 w s.p.t
  first : Holds x (5+w) w s.first
  last : Holds x (5+2*w) w s.last
  bit : x (5+3*w) = b
  index : Holds x (5+3*w+1) w i

def move (j i : Nat) (s : State) (go b : Bool) := if go then Frames.next j i s b else s

private theorem transition (j i : Nat) (s : State) (go b : Bool) (h0 : j = 0 → s.first = 0) :
    let z := move j i s go b
    z.p.d = (if go then !s.p.d && b else s.p.d) ∧
    z.p.o = (if tag s go then b else s.p.o) ∧
    z.p.t = s.p.t+(close s go b).toNat ∧
    z.first = (if j = 0 then 0 else
      if close s go b && decide (j-1=s.p.t) then i+1 else s.first) ∧
    z.last = (if close s go b && decide (j=s.p.t) then i else s.last) := by
  cases go <;> cases b <;> cases hd : s.p.d <;>
    simp [move,Frames.next,pstep,close,tag,hd] <;> first | exact h0 | (split_ifs <;> omega)

private theorem update (x : Bus) (w target t a b : Nat) (c : Bool)
    (u v : Block) (h : x 0 = c) (ht : t < 2^w) (hc : Holds x 5 w t)
    (hu : ∀ i < w, u.run x i = a.testBit i)
    (hv : ∀ i < w, v.run x i = b.testBit i) (l : Nat) (hl : l < w) :
    (seq (pair 1 (band (wire 0) (seq (wire 5) (isValue w target))) (pair w u v))
      (mux w)).run x l = (if c && decide (target=t) then a else b).testBit l := by
  rw [seq_run,mux_bit _ l hl,pair_run,append_left (by decide : 0<1),band_bit,wire_id,h,
    seq_run,isValue_bit _ ht (by intro i hi;rw [wire_at,hc _ hi]),append_right,
    Nat.add_assoc,append_right,pair_run,append_left hl,append_right,hu l hl,hv l hl]
  split <;> rfl

private theorem sum_count (h : Prepared w x s go b i) (l : Nat) (hl : l < w) :
    (binary w (add w) (wire 5) (pair 1 (wire 0) (constant 0))).run x l =
      (s.p.t+(close s go b).toNat).testBit l := by
  rw [binary_run]
  apply add_low _ _ _ _ _ l hl
  · intro t ht
    rw [append_left ht,wire_at,h.count t ht]
  · intro t ht
    rw [append_right,pair_run,wire_id,constant_run,Nat.testBit_bool_toNat]
    cases t <;> simp [append,h.close]

theorem advance (h : Prepared w x s go b i) (ht : s.p.t < 2^w) (h0 : j=0 → s.first=0) :
    Registers w ((fieldAdvance w j).run x) (move j i s go b) := by
  obtain ⟨hd,ho,hc,hf,hl⟩ := transition j i s go b h0
  rw [fieldAdvance,pair_run,pair_run,pair_run,pair_run]
  constructor
  · rw [append_left (by decide : 0<1),choose_spec,band_bit,inv_bit]
    simp only [wire_at,Nat.add_zero,h.go,h.data,h.bit,hd]
  · change append 1 _ _ (1+0) = _
    rw [append_right,append_left (by decide : 0<1),choose_spec]
    simp only [wire_at,Nat.add_zero,h.tag,h.bit,h.opened,ho]
  · intro l hb
    rw [show 2+l = 1+(1+l) by omega,append_right,append_right,append_left hb,hc]
    exact sum_count h l hb
  · intro l hb
    rw [show 2+w+l = 1+(1+(w+l)) by omega,append_right,append_right,append_right,append_left hb,hf]
    by_cases he : j=0
    · rw [ite_eq_left he,ite_eq_left he,constant_run]
    rw [ite_eq_right he,ite_eq_right he]
    refine update x w (j-1) s.p.t (i+1) s.first _ _ _ h.close ht h.count ?_ ?_ l hb
    · intro z hz
      rw [binary_run]
      apply add_low _ _ _ _ _ z hz
      · intro t h'
        rw [append_left h',wire_at,h.index t h']
      · intro t _
        rw [append_right,constant_run]
    · intro z hz
      rw [wire_at,h.first z hz]
  · intro l hb
    rw [show 2+2*w+l = 1+(1+(w+(w+l))) by omega,append_right,append_right,append_right,
      append_right,hl]
    exact update x w j s.p.t i s.last _ _ _ h.close ht h.count
      (by intro z hz;rw [wire_at,h.index z hz]) (by intro z hz;rw [wire_at,h.last z hz]) l hb

end Frames

end AdvancedCryptography.ExpLUT.Arch.NAND
