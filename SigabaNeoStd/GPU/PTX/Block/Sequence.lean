import SigabaNeoStd.GPU.PTX.Block.Lane

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


/-! Sequential execution of a bounded loop with a per-iteration write
footprint. Each written byte gets its final value and is not read in
this loop. Subsequent loops can use those bytes through Spec.seq. -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {n : ℕ}

theorem Lane.mapStores (I : ℕ → Thread → Prop) (W : ℕ → Loc → Prop)
    (step : ∀ j < n, ∀ a, I j a → ∃ b, Lane P t R M N a b (W j) ∧ I (j+1) b)
    (free : ∀ j < n, ∀ l, W j l → ¬ R l)
    (start : I 0 s) :
    ∃ z, Lane P t R M N s z (fun l => ∃ j < n, W j l) ∧ I n z := by
  induction n with
  | zero =>
    refine ⟨s,?_,start⟩
    rw [show (fun l => ∃ j < 0, W j l) = blank by funext l;simp [blank]]
    exact Lane.nil _
  | succ k ih =>
    obtain ⟨u,first,hu⟩ := ih (fun j hj => step j (by omega)) (fun j hj => free j (by omega))
    obtain ⟨v,last,hv⟩ := step k (by omega) u hu
    have both := first.append last (by
      rintro l ⟨j,hj,h⟩
      exact free j (by omega) l h)
    have e : (fun l => (∃ j < k, W j l) ∨ W k l) = (fun l => ∃ j < k+1, W j l) := by
      funext l
      apply propext
      constructor
      · rintro (⟨j,hj,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨k,by omega,h⟩
      · rintro ⟨j,hj,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a|rfl
        · exact .inl ⟨j,a,h⟩
        · exact .inr h
    exact ⟨v,e ▸ both,hv⟩

end PtxSym.Block
