import ExpLUT.HelperLane

/-! Worst-case cost including signed digits, full-residue updates and the online pass. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


private theorem count {f : Nat → List Access} (i n k : Nat)
    (bound : ∀ i, (f i).length ≤ k) : (unroll f i n).length ≤ n*k := by
  induction n generalizing i with
  | zero => simp [unroll]
  | succ n ih =>
    rw [unroll,List.length_append,Nat.succ_mul]
    have := bound i
    have := ih (i+1)
    omega

private theorem iterBound {p : Lane} (shape : p.L = 4 ∨ p.L = 7) (k : Nat) :
    (p.iter k).length ≤ 17+275*p.L := by
  have rounds : ∀ j, (p.round k j).length ≤ 131 := by
    intro j
    unfold Lane.round
    rcases shape with h|h <;> rw [h] <;> exact le_rfl
  have coeff (z : Nat) : (p.coeffAt k z).length ≤ 1+p.L := by
    rw [Lane.coeffAt,List.length_cons,Lane.moduli]
    split <;> simp
  have h := count (f := p.coeffAt k) 0 16 (1+p.L) coeff
  have h1 := count (f := p.round k) 0 p.L 131 rounds
  have h2 := count (f := p.storeDigit k) 0 (words p.L) 1 (fun _ => le_rfl)
  have h3 := count (f := Switch.clearAt) 0 (words p.L) 1 (fun _ => le_rfl)
  have h4 := count (f := p.reloadAt k) 0 (words p.L) 1 (fun _ => le_rfl)
  have h5 := count (f := p.copyAt k) 0 (words p.L) 1 (fun _ => le_rfl)
  have eq : words p.L = 32*p.L := rfl
  simp only [Lane.iter,List.length_append,List.length_cons,List.length_nil]
  omega

end Helper
open Helper
open Switch (unroll)

theorem helper_length {p : Lane} (shape : p.L = 4 ∨ p.L = 7) :
    p.trace.length ≤ 82353 := by
  have upd (j z : Nat) : (p.update j z).length ≤ 2 := by
    unfold Lane.update
    split_ifs <;> simp_all
  have extra : p.extra.length ≤ p.L*(16*2) := by
    unfold Lane.extra
    split
    · exact Helper.count _ _ _ (fun j => Helper.count _ _ _ (upd j))
    · simp
  have h := Helper.count (f := p.iter) 0 (6*p.L) (17+275*p.L) (Helper.iterBound shape)
  have h1 := Helper.count (f := p.zero) 0 (Helper.words p.L) 1 (fun _ => le_rfl)
  have h2 := Helper.count (f := p.storeAt) 0 (Helper.words p.L) 1 (fun _ => le_rfl)
  have eq : Helper.words p.L = 32*p.L := rfl
  simp only [Lane.trace,Lane.args,Lane.final,List.length_append,List.length_cons,List.length_nil]
  have max : 6*p.L*(17+275*p.L) ≤ 81564 := by rcases shape with t|t <;> simp [t]
  rcases shape with t|t <;> omega

#print axioms helper_length
end ExpLUT
