import PE.ExpLUT.Practical.PackedEval.Rows
import PE.ExpLUT.Practical.PackedEval.Sparse

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
/-- The expansion is shared across all rows and both halves.
Each output column reads the two adjacent columns in its own half. -/
def lutDot (x : RowBuf) (v : Buffer) (k j : ℕ) :=
  dot (fun d : Fin 2 => x (k*30+first j+d))
    (fun d : Fin 2 => ntt (digits (gadget v j) (first j+d)))

def lutAdd (X : Grid) (b s e : ℕ) (out : Grid) : Grid := fun i _ j =>
  add (out i 0 j) (lutDot (X i b) (fill s e 256) (j/30) (j%30))

theorem lut_dot {x : RowBuf} {A : ℕ → R} (s e : ℕ)
    (hx : ∀ j < 60, Spectrum false (x j) (A j)) (hk : k < 2) (hj : j < 30) :
    Spectrum false (lutDot x (fill s e 256) k j) (twoTerms A (lutRef s e) k j) := by
  have h := first_eq hj
  have hf (d : Fin 2) : first j+d.val<30 := by omega
  have hv := gad_spec (filled s e) hj
  apply dot_spec (k := 2) (X := fun d => A (k*30+(first j+d.val)))
    (Y := fun d => Compact.dec calendar (first j+d.val) (gadRef (lutRef s e) j))
    (hk := by decide)
  · intro d
    rw [add_assoc]
    exact hx _ (by omega)
  · exact fun d => (hv.digits (hf d)).forward

def tableStep (A : State) (s : Fin date.depth) (e : ℕ) : State :=
  (Compact.product calendar A.1 (lut date s e),
    Compact.product calendar (fun _ => A.2) (lut date s e) 0)

theorem table_row (A : State) (s : Fin date.depth) (e i j : ℕ) :
    want (tableStep A s e) i j =
    Compact.product calendar (fun _ => want A i) (lut date s e) 0 j := by
  simp only [want,tableStep,Compact.product]
  by_cases h : i<2
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

theorem lut_link {X Y : Grid} {A B : State} (s : Fin date.depth) (e : ℕ)
    (hx : Linked X b r A) (hy : Linked Y 0 r B) :
    Linked (lutAdd X b s e Y) 0 r (B + tableStep A s e) := by
  intro i hi j hj
  have he := lut_dot s.val e (hx _ hi) (show j/30 < 2 by omega) (show j%30<30 by omega)
  refine rel ((hy _ hi _ hj).add he) ?_
  have heq : want (B+tableStep A s e) i j = want B i j + want (tableStep A s e) i j := by
    simp only [want];split <;> rfl
  rw [heq,table_row,table_product _ _ _ hj];rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
