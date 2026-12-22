import PE.ExpLUT.Practical.CircuitUniformBillTest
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
include s steps

theorem retry {m k b : ℕ} {q : Kernel} {p : Probe} {d : ℕ → Addr}
    (u : m ≤ n) (v : k ≤ n) (g : b ≤ n) (c : FitsProbe p n)
    (h : FitsKernel q n) (l : x.length ≤ n)
    (a : ∀ i < m, ∀ j ≤ r, addr (d i) r j ≤ 30*w) :
    Bill w (50*w) (unfoldBook (Portable.schedule m k b p q d x) r) := by
  have h₁ := s.wide
  have h₂ := s.pos
  let z := shiftA m b
  let y := plus z (k+1)
  let f := plus y (base m)
  have t (j : ℕ) : addr z r j ≤ 2*w := by
    have e := (Nat.mul_le_mul_left r g).trans steps
    rw [Nat.mul_comm] at e
    rw [addr_shift]; omega
  have t₁ (j : ℕ) : addr y r j ≤ 4*w := by
    rw [addr_plus]; have := t j; omega
  have t₂ (j : ℕ) : addr f r j ≤ 8*w := by
    rw [addr_plus,base]; have m₁ := t₁ j; omega
  have B : Bill w (6*n) (Op.start.tag ++
      render (pre z k ++ Portable.blit (k+1) (plus f m) (plus z) ++ Portable.blit m y d) r r) := by
    rw [render_append,render_append,←List.append_assoc,←List.append_assoc,render_pre]
    have := t r
    have m₁ := t₁ r
    have m₂ := t₂ r
    apply Bill.le (Bill.add (Bill.add (reader s _ _ (by omega))
      (copies s (by rw [addr_plus]; omega) (by intro i e; rw [addr_plus]; omega)))
      (copies s (by omega) (fun i h => a i h _ le_rfl))) (by omega)
  have Q : Bill w (6*w) ((List.range r).reverse.flatMap fun j =>
      render (Portable.blit m f d ++ (attempts m k x p).flatMap (atBase y)) r j) := by
    apply Bill.le (flat (n := 6*n) ?_)
      (by rw [List.length_reverse,List.length_range,Nat.mul_left_comm]; omega)
    intro i e
    have e' := List.mem_range.mp (List.mem_reverse.mp e)
    have m₂ := t₂ i
    rw [render_append]
    exact ((copies s (by omega) (fun j j' => a j j' i e'.le)).add
      (attempt s c u v l _ ((t₁ i).trans (by omega)))).le (by omega)
  have D : Bill w (5*n) (render (Portable.blit m f (plus y) ++
      finish f (Param.install m k x q)) r 0) := by
    have m₁ := t₁ 0
    have m₂ := t₂ 0
    rw [render_append]
    apply Bill.le ((copies s (by omega) (by intro i e; rw [addr_plus]; omega)).add
      (ending s h u v l _ (by omega))) (by omega)
  exact ((B.add Q).add D).le (by omega)

theorem keyCalls {q : Key} (e : FitsKey q n) (l : x.length ≤ n) (mode : Mode) :
    let c := Wiring.call q ((false,true),mode,r) x
    Bill w (50*w) (unfoldBook c.1 c.2) := by
  have h := s.wide
  have b := e.front
  have c := e.gap
  have d := e.col
  have f := (Nat.mul_le_mul_left r b).trans steps
  have g := (Nat.mul_le_mul_left r c).trans steps
  have z := (Nat.mul_le_mul_left r d).trans steps
  rcases mode with ⟨_|_,_|_⟩
  · exact (onceBill s e.basic l).le (by omega)
  · exact (onceBill s e.basic l).le (by omega)
  · obtain ⟨u,v,k⟩ := e.indexed
    apply retry s steps u v b e.pick k l (d := indexAddr q.schedules.front q.schedules.gap)
    intro i hi j hj
    have t := (Nat.mul_le_mul_right _ hj).trans f
    have a := Nat.mul_le_mul_right q.schedules.gap (min_le_right j 1)
    simp only [indexAddr]
    split <;> simp only [addr,zero_mul,Nat.add_zero] <;> nlinarith
  · by_cases hr : r = 0
    · subst r
      exact (onceBill s e.zero l).le (by omega)
    obtain ⟨u,v,k⟩ := e.rows
    simp only [Wiring.call,Key.rowCall,hr,↓reduceIte]
    apply retry s (r := r-1) (by exact (Nat.mul_le_mul_right n (Nat.sub_le r 1)).trans steps)
      u v c e.column k l
    intro i hi j hj
    have a := Nat.div_mul_le_self (i-q.schedules.front) q.schedules.col
    have p := Nat.mul_le_mul (a.trans (show i-q.schedules.front ≤ n by omega)) (Nat.sub_le r 1)
    have t := (Nat.mul_le_mul_right _ (hj.trans (Nat.sub_le r 1))).trans z
    have o := (Nat.mul_le_mul_right _ (Nat.sub_le r 1)).trans g
    rw [Nat.mul_comm n] at p
    rw [Nat.mul_comm] at t o
    simp only [rowAddr]
    split_ifs <;> simp only [addr,zero_mul,Nat.add_zero] <;> omega

end Meter
end ExpLUTSaved.Uniform
