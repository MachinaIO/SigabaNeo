import PE.RingBTVW.LayerCircuitSpace

namespace AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Family

private theorem rename_counter {a b} (u : Fin a → Fin b) (t c : Fin a) (n : ℕ) :
    map u (XProg.natP t c n).flat = (XProg.natP (u t) (u c) n).flat := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [XProg.natP,XProg.natP]; rfl
    | succ n =>
      rw [XProg.natP,XProg.natP]
      split <;> simp only [XProg.flat,map,ih _ (by omega : (n+1)/2 < n+1)] <;> rfl

private theorem seq_exact {j} (p q : XProg j)
    (hp : ∀ l, p.flat.timeBoundT l = p.timeBoundT l) (hq : ∀ l, q.flat.timeBoundT l = q.timeBoundT l)
    (l : Fin j → ℕ) : (p.seq q).flat.timeBoundT l = (p.seq q).timeBoundT l := by
  simp only [XProg.flat,timeBoundT_seq,XProg.timeBoundT_seq,hp,hq,XProg.lenBoundT_flat]

private theorem counter_clock {j} (t c : Fin j) (n : ℕ) (l : Fin j → ℕ) :
    (XProg.natP t c n).flat.timeBoundT l = (XProg.natP t c n).timeBoundT l := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases n with
    | zero => rw [XProg.natP]; rfl
    | succ n =>
      rw [XProg.natP]
      split
      · exact seq_exact _ _ (ih _ (by omega)) (fun _ => rfl) l
      · exact seq_exact _ _ (seq_exact _ _ (ih _ (by omega)) (fun _ => rfl)) (fun _ => rfl) l

private theorem template_physical {a b} (u : Fin a ↪ Fin b) (c : Fin a) (xs : List (Fin a × ℕ))
    (M : ℕ) (room : ∀ x ∈ xs, c ≠ x.1 ∧ x.2 ≤ M) (l : Fin b → ℕ) (space : ∀ i, l i ≤ M) :
    (map u (RingBTVW.Prog.tmplP c xs).flat).timeBoundT l ≤
      (xs.length+1)*((2*M+1)*(4*M+12)) := by
  induction xs generalizing l with
  | nil =>
    change 2*supB l+3 ≤ (0+1)*((2*M+1)*(4*M+12))
    have h := XProg.supB_le_of space
    simp only [Nat.zero_add,one_mul]
    nlinarith
  | cons x xs ih =>
    obtain ⟨ne,le⟩ := room x (by simp)
    let q := XProg.natP (u x.1) (u c) x.2
    have data := XProg.natP_bounds (u.injective.ne ne) x.2 l M space le
    have cap : ∀ i, q.lenBoundT l i ≤ M := by
      intro i
      apply (data.1 i).trans
      simp only [XProg.natB]
      split_ifs <;> first | exact le | exact space i | exact max_le (space _) le
    change (map u ((XProg.natP x.1 c x.2).flat.seq (RingBTVW.Prog.tmplP c xs).flat)).timeBoundT l ≤ _
    simp only [map,timeBoundT_seq,rename_counter,counter_clock,XProg.lenBoundT_flat]
    have tail := ih (fun y hy => room y (List.mem_cons_of_mem _ hy)) _ cap
    have cost := data.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 1))
    exact (Nat.add_le_add cost tail).trans_eq (by simp only [List.length_cons]; ring)

private def limit (N K k d : ℕ) := N*K + N + K + (d + RingBTVW.Algo.nT k + 2*k) + 1

private theorem room {N K k} (c : Conf N K k) (x : Fin 256 × ℕ) (h : x ∈ RingBTVW.Prog.decTmpl c) :
    (120 : Fin 256) ≠ x.1 ∧ x.2 ≤ limit N K k c.d := by
  simp only [RingBTVW.Prog.decTmpl,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first | decide | (dsimp only [limit]; omega)

attribute [local irreducible] PolyCost
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000 in
/-- Time for the actual counter construction when placed on a physical tape bank. -/
theorem template_clock {j} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    PolyCost (fun n => (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (c n))).flat).timeBoundT (l n)) 34 := by
  intro m c
  let lim n := limit (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
  let M n := max (supB (l n)) (lim n)
  have hn := ring_upper S
  have hk := width_upper S
  have two := (PolyCost.const 2).mul (digits_upper S)
  have bound : PolyCost lim 6 := ((((hn.mul hk).add hn).add hk).add
    (((columns_upper S).add ((PolyCost.const 1).add (two.add two))).add two)).add (PolyCost.const 1)
  have peak : PolyCost M 17 := space.max bound
  apply ((PolyCost.const 11).mul ((((PolyCost.const 2).mul peak).add (PolyCost.const 1)).mul
    (((PolyCost.const 4).mul peak).add (PolyCost.const 12)))).mono
  intro n
  exact template_physical u 120 (RingBTVW.Prog.decTmpl (c n)) (M n)
    (fun x h => ⟨(room (c n) x h).1,((room (c n) x h).2).trans (le_max_right (supB (l n)) (lim n))⟩)
    (l n) (fun i => (le_supB (l n) i).trans (le_max_left _ _))

end AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost
