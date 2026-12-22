import PE.ExpLUT.Practical.CircuitUniformBillRetry
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Portable Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

variable (s : Scale n w) (steps : r*n ≤ w)
include s

theorem plain {q : Block} (h : FitsBlock q n) : Bill w (50*w)
    (unfoldBook q.plain.1 q.plain.2) := by
  have u := s.wide
  have v := s.pos
  obtain ⟨a,b,c⟩ := h
  rw [Block.plain,Depth.once_stream,Kernel.stream]
  have e := cap s c 0 (by omega)
  rw [move_zero] at e
  exact ((reader s _ _ (by omega)).add e).le (by omega)

theorem single {q : Block} (h : FitsBlock q n) (l : x.length ≤ n) :
    Bill w (160*w) (codeword (q.call x)) := by
  have u := s.wide
  have v := s.pos
  have a := h.coins
  have b := h.inputs
  have f := (onceBill s h l).le (show 7*n ≤ 10*w by omega)
  have p : 150*w ≤ w*(150*w) := Nat.le_mul_of_pos_left _ (by omega)
  rw [codeword,gen]
  change Bill w _ (unary (q.coins+0*0) ++
      unary (width (q.coins+0*0) q.inputs (unfoldBook (q.call x).1 (q.call x).2).length) ++
      unfoldBook (q.call x).1 (q.call x).2)
  simp only [Bill,width,List.length_append,Assembler.unary_length,zero_mul,Nat.add_zero] at f ⊢
  rw [Nat.mul_assoc] at f ⊢
  omega

include steps
theorem coins {q : Key} (e : FitsKey q n) (mode : Mode) :
    q.coins ([],[],[],(false,true),mode,r) ≤ 2*w := by
  have p := s.wide
  have a := e.indexed.coins
  have b := e.zero.coins
  have c := e.basic.coins
  have f := (Nat.mul_le_mul_left r e.front).trans steps
  have g := (Nat.mul_le_mul_left r e.gap).trans steps
  rw [Nat.mul_comm] at f g
  simp only [Key.coins]
  split_ifs <;> omega

theorem body {p : Shape} (e : (encShape p).length ≤ n) (l : x.length ≤ n)
    (d₁ : t ≤ n) (d₂ : t*n ≤ w) (q mode : Mode) :
    Bill w (160*w) (Wiring.generate p (q,mode,r) t x) := by
  change ((encPair encBlock (encPair encBlock (encPair encBlock (encPair encScan encKey))))
    (p.setup,p.enc,p.dec,p.scan,p.key)).length ≤ n at e
  simp only [length_encPair] at e
  have k := key (k := p.key) (n := n) (by omega)
  rcases q with ⟨_|_,_|_⟩
  · exact single s (block (p := p.setup) (by omega)) l
  · exact linkBill s k.scan d₁ d₂ (coins s steps k mode)
      (c := Wiring.call p.key ((false,true),mode,r) x) (keyCalls s steps k l mode)
  · exact single s (block (p := p.enc) (by omega)) l
  · exact linkBill s (scan (p := p.scan) (by omega)) d₁ d₂ (Nat.zero_le _)
      (c := p.dec.plain) (plain s (block (by omega)))

omit s steps
def units (p : Shape) (q : Query) (t k : ℕ) :=
  let n := (encShape p).length+k+t+1
  (q.2.2+t+1)*n

theorem serialized (p : Shape) (q : Query) (t : ℕ) (x : List Bool) :
    (Wiring.generate p q t x).length ≤ 24000*(units p q t x.length)^2 := by
  rcases q with ⟨j,v,r⟩
  let n := (encShape p).length+x.length+t+1
  let w := (r+t+1)*n
  have b : Scale n w := ⟨Nat.succ_pos _,Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  have e := body (p := p) (x := x) (t := t) (r := r) b
    (Nat.mul_le_mul_right _ (by omega)) (by unfold n; omega) (by unfold n; omega)
    (by unfold n; omega) (Nat.mul_le_mul_right _ (by omega)) j v
  exact Nat.le_trans e (by change 160*w*(150*w) ≤ 24000*w^2; exact le_of_eq (by ring))

end Meter
end ExpLUTSaved.Uniform
