import PE.RingBTVW.LayerGateInitialization
import SigabaNeoStd.Lattices.ProgAlgo.ValPhysicalCost
import SigabaNeoStd.Machines.Prog.LeadingDegree

namespace AdvancedEncryption.RingBTVW.LayerProgram.RegisterDegree

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
attribute [local irreducible] LeadingDegree PolyCost

/-- Register word degrees. Every copy edge of the compiled NAND is checked below. -/
private def ranks : List ℕ := [
  8,8,8,8,8,8,8,8,8,8,8,8,2,2,10,10,10,10,10,10,
  2,10,2,10,10,10,10,0,8,0,10,8,16,12,14,16,16,6,6,6,
  0,0,0,0,0,0,14,4,4,4,4,14,16,12,14,2,2,10,16,6,
  16,16,16,16,16,16,16,16,14,10,0,0,0,0,2,4,14,14,14,8,
  12,4,4,14,2,2,2,0,0,0,0,2,4,4,12,10,0,14,16,10,
  17,17,1,0,17,17,1,1,1,16,16,17,17,1,1,0,0,0,0,0]
def rank (i : Fin 120) := ranks.getD i.val 0
abbrev interpreter := rloopC nandC
theorem copies_fit : validB 8 rank interpreter = true := by decide +kernel

/-- The leading degree of the interpreter's clock when one gate call has degree `g`. -/
def rateWith (g : ℕ) : Code → ℕ
  | .gate .. => g
  | .mvV .. => 25
  | .mv _ _ c | .drop _ c => 17+rank c
  | .rep i p => rank i + max 17 (rateWith g p)
  | .seq p q | .ifb _ p q => max (rateWith g p) (rateWith g q)
  | _ => 17

abbrev rate := rateWith 33

theorem interpreter_rate : rate interpreter = 48 := by decide +kernel

/-- With a public NAND of degree 26 (KeyGen), the interpreter has degree 41. -/
theorem interpreter_rate_public : rateWith 26 interpreter = 41 := by decide +kernel

theorem constRate (v : ℕ) : LeadingDegree (fun _ => v) 0 :=
  LeadingDegree.of_polyCost (PolyCost.const v)

theorem time_rateWith {M V G : ℕ → ℕ} {B : ℕ → Fin 120 → ℕ} {g : ℕ}
    (peak : LeadingDegree M 17) (operand : LeadingDegree V 8) (gate : LeadingDegree G g)
    (word : ∀ i, LeadingDegree (fun n => B n i) (rank i)) (c : Code) :
    LeadingDegree (fun n => physicalTime (M n) (V n) (G n) (B n) c) (rateWith g c) := by
  have scan := ((constRate 2).mul peak).add (constRate 3)
  induction c with
  | gate => exact gate
  | mvV => exact scan.mul ((constRate 4).add ((constRate 6).mul operand))
  | mv d s t => exact scan.mul (by simpa using (constRate 4).add ((constRate 6).mul (word t)))
  | drop t c => exact scan.mul (by simpa using (constRate 3).add ((constRate 3).mul (word c)))
  | tl | cp | clr | nop => exact scan
  | seq p q a b => exact a.add b
  | ifb i p q a b => simpa [rateWith,physicalTime] using (a.max b).add (constRate 1)
  | rep i p ih =>
    simpa [rateWith,physicalTime,Nat.max_zero] using ((word i).mul ((scan.add ih).add (constRate 1))).add (constRate 2)

theorem time_rate {M V G : ℕ → ℕ} {B : ℕ → Fin 120 → ℕ}
    (peak : LeadingDegree M 17) (operand : LeadingDegree V 8) (gate : LeadingDegree G 33)
    (word : ∀ i, LeadingDegree (fun n => B n i) (rank i)) (c : Code) :
    LeadingDegree (fun n => physicalTime (M n) (V n) (G n) (B n) c) (rate c) :=
  time_rateWith peak operand gate word c

theorem valid_of_rank (c : Code) (h : validB 8 rank c = true) (f : ℕ → ℕ) (hf : Monotone f)
    (V : ℕ) (hV : V ≤ f 8) : validB V (fun j => f (rank j)) c = true := by
  induction c with
  | gate d a b => exact decide_eq_true (hV.trans (hf (of_decide_eq_true h)))
  | cp d s => exact decide_eq_true (hf (of_decide_eq_true h))
  | rep i c ih => exact ih h
  | seq p q a b | ifb _ p q a b =>
    exact Bool.and_eq_true_iff.mpr ⟨a (Bool.and_eq_true_iff.mp h).1,b (Bool.and_eq_true_iff.mp h).2⟩
  | _ => rfl

theorem tree_degree (S : ℕ) : LeadingDegree
    (fun n => treeHeight (degree (parameterIndex S n)) (digits (parameterIndex S n))) 0 := by
  apply ((constRate 65).add ((constRate 6).mul ((constRate (Nat.clog 2 (3+S*1020))).add LeadingDegree.size))).mono
  intro n
  apply (tree_rounds_log_bound S n).trans
  have h : Nat.clog 2 (n+1) ≤ n.size := Nat.clog_le_of_le_pow (Nat.lt_size_self n)
  omega

theorem wire_degree (S : ℕ) (N K V slot : ℕ → ℕ) (one zero : ℕ → List Bool)
    (hn : LeadingDegree N 4) (hk : LeadingDegree K 2) (hv : LeadingDegree V 8)
    (hs : LeadingDegree slot 16) (h1 : ∀ n, (one n).length = V n)
    (h0 : ∀ n, (zero n).length = V n)
    (ht : LeadingDegree (fun n => treeHeight (N n) (K n+1)) 0)
    (i : Fin 120) : LeadingDegree (fun n =>
      (wireTemplates S n (N n) (K n) (3+n*(S*1020)) (V n) (slot n) (one n) (zero n) i).length)
      (rank i) := by
  have idx : LeadingDegree (fun n : ℕ => n) 1 := LeadingDegree.of_polyCost PolyCost.index
  have sub : LeadingDegree (fun n => N n-1) 4 := hn.mono (fun _ => Nat.sub_le ..)
  rcases i with ⟨j,hj⟩
  interval_cases j <;>
    simp only [wireTemplates,operandWidth,List.length_replicate,List.length_cons,List.length_nil,
      List.length_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,h1,h0] <;>
    apply LeadingDegree.weaken
  all_goals first
    | with_reducible solve | repeat' first | assumption | exact constRate _ | apply LeadingDegree.mul | apply LeadingDegree.add
    | simp only [rank]; decide +kernel

theorem leading_sup {k d : ℕ} (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, LeadingDegree (f i) d) (s : Finset (Fin k)) :
    LeadingDegree (fun n => s.sup (fun i => f i n)) d := by
  induction s using Finset.induction_on with
  | empty => simpa using (constRate 0).weaken (Nat.zero_le d)
  | insert a s ha ih => simpa [Finset.sup_insert] using (hf a).max ih

theorem poly_sup {k d : ℕ} (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, PolyCost (f i) d) (s : Finset (Fin k)) :
    PolyCost (fun n => s.sup (fun i => f i n)) d := by
  induction s using Finset.induction_on with
  | empty => simpa using (PolyCost.const 0).weaken (Nat.zero_le d)
  | insert a s ha ih => simpa [Finset.sup_insert] using (hf a).max ih

end AdvancedEncryption.RingBTVW.LayerProgram.RegisterDegree
