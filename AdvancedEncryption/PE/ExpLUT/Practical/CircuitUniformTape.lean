import PE.ExpLUT.Practical.CircuitUniformRing

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Net
open ExpLUTSaved.Net (read read_succ read_lt Tape)
variable {S : Type} {G H : Ctx S} {n m : ℕ} {coin : S → List Bool}

def Bus (G : Ctx S) (n : ℕ) (x : S → List Bool) :=
  (∀ t, (x t).length = n) ×' ∀ i, i < n → Known G (fun t => (x t)[i]?.getD false)
def Bus.trans (h : Bus G n coin) (e : G ≼ₛ H) : Bus H n coin :=
  ⟨h.1,fun i hi => (h.2 i hi).inc e⟩

def Bus.word (w : Bus G m coin) (i n : ℕ) (h : i+n ≤ m) :
    Word G (fun t => read i n (coin t)) := by
  induction n with
  | zero => exact wc 0
  | succ n ih =>
    intro j
    have eq (t : S) := read_succ (n := n) (i := i) (coin t) (by rw [w.1 t]; omega)
    simp only [eq]
    cases j with
    | zero =>
      convert w.2 (i+n) (by omega) using 1
      funext t
      rw [Nat.testBit_zero]
      cases (coin t)[i+n]?.getD false <;> simp
    | succ j =>
      have e (x : ℕ) (b : Bool) : (2*x+b.toNat)/2 = x := by cases b <;> simp; omega
      simp only [Nat.testBit_succ,e]
      exact ih (by omega) _

end Net

open ExpLUTSaved.Uniform.Net
open ExpLUTSaved.Net (read_lt)
namespace Draw
open ExpLUTSaved.Residue
variable {m : ℕ}
def trials_net {S : Type} {D : Ctx S} {coin : S → List Bool} (h : Bus D m coin) (start d : ℕ) (is : List ℕ)
    (hi : ∀ j ∈ is, start+64*j+64 ≤ m) :
    Σ H, Plan D H (is.length*trialCost) ×'
      Word H (fun t => tag (is.findSome? (trial (coin t) start d))) ×'
      Fits (fun t : S => tag (is.findSome? (trial (coin t) start d))) 65 := by
  induction is generalizing D with
  | nil => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0,fun _ => by change 0 < 2^65; decide⟩
  | cons j is ih =>
    have hj := hi j (by simp)
    let a := fun t : S => ExpLUTSaved.Net.read (start+64*j) 64 (coin t)
    have ha : Fits a 64 := fun t => read_lt _ _ _ (by rw [h.1 t]; exact hj)
    have ka : Word D a := fun i => h.word _ _ hj i
    obtain ⟨H,p,k,hk⟩ := ih h (fun i he => hi i (by simp [he]))
    by_cases hd : 0 < d ∧ d ≤ radix
    · obtain ⟨_,q,x⟩ := RingNet.reduce (k := 64) d hd.1 hd.2 (ka.up p) ha
      have hv : Fits (fun t => a t%d+1) 65 := fun t => by
        have := ha t
        have := Nat.mod_le (a t) d
        dsimp
        omega
      obtain ⟨_,u,y⟩ := Net.add x (wc 1) hv
      obtain ⟨_,v,z⟩ := less (ka.up ((p.seq q).seq u)) (wc (radix%d))
        (ha.pad (by decide : 64 ≤ 65)) (fun _ => by
          have := Nat.mod_le radix d
          unfold radix at *
          omega)
      obtain ⟨_,w,word⟩ := mux z (k.up ((q.seq u).seq v)) (y.up v) hk hv
      have eq : (fun t : S => tag ((j::is).findSome? (trial (coin t) start d))) =
          fun t => if decide (a t < radix%d) then tag (is.findSome? (trial (coin t) start d))
            else a t%d+1 := by
        funext t
        rw [List.findSome?_cons]
        by_cases e : a t < radix%d
        · have ht : trial (coin t) start d j = none := ite_eq_left e
          rw [ht,decide_eq_true e]; rfl
        · have ht : trial (coin t) start d j = some (a t%d) := ite_eq_right e
          rw [ht,decide_eq_false e]; rfl
      rw [eq]
      refine ⟨_,((((p.seq q).seq u).seq v).seq w).weaken (by
        rw [List.length_cons,Nat.succ_mul is.length]; unfold trialCost modStep RingNet.modStep; omega),word,?_⟩
      intro t
      dsimp only
      split
      · exact hk t
      · exact hv t
    · have he : radix % d = radix := by
        by_cases hz : d = 0
        · rw [hz,Nat.mod_zero]
        · exact Nat.mod_eq_of_lt (by omega)
      have eq (t : S) : trial (coin t) start d j = none := by
        unfold trial
        rw [he]
        exact ite_eq_left (ha t)
      simp only [List.findSome?_cons,eq]
      exact ⟨_,p.weaken (by rw [List.length_cons,Nat.succ_mul]; omega),k,hk⟩

variable (start : ℕ)
def bounded_net (d : ℕ) (hi : start+ub ≤ m)
    {S : Type} {D : Ctx S} {coin : S → List Bool} (h : Bus D m coin) :
    Σ H, Plan D H (128*trialCost) ×'
      Word H (fun t => tag (bounded (coin t) start d)) ×'
      Fits (fun t : S => tag (bounded (coin t) start d)) 65 := by
  have aux (j : ℕ) (hj : j ∈ List.range 128) : start+64*j+64 ≤ m := by
    rw [List.mem_range] at hj
    unfold ub at *
    omega
  have ok := trials_net h start d _ aux
  rw [List.length_range] at ok
  exact ok

end Draw

end ExpLUTSaved.Uniform
