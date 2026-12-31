import SigabaNeoStd.GPU.PTX.Block.Lane

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! In-place iteration over disjoint records. A thread may load its own
record before publishing the new bytes. No later iteration can observe
those stores through an unrelated record. -/

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s : Thread} {n : ℕ}

theorem Lane.mapInPlace (I : ℕ → Thread → Prop) (W : ℕ → Loc → Prop)
    (step : ∀ j < n, ∀ a, I j a → ∃ b, Lane P t (W j) M N a b (W j) ∧ I (j+1) b)
    (disjoint : ∀ i < n, ∀ j < n, ∀ l, W i l → W j l → i = j) (start : I 0 s) :
    ∃ z, Lane P t (fun l => ∃ j < n, W j l) M N s z (fun l => ∃ j < n, W j l) ∧ I n z := by
  induction n with
  | zero =>
    refine ⟨s,?_,start⟩
    rw [show (fun l => ∃ j < 0, W j l) = blank by funext l;simp [blank]]
    exact Lane.nil _
  | succ k ih =>
    obtain ⟨u,head,hu⟩ := ih (fun j hj => step j (by omega))
      (fun i hi j hj => disjoint i (by omega) j (by omega))
    obtain ⟨v,tail,hv⟩ := step k (by omega) u hu
    have before : Lane P t (fun l => ∃ j < k+1, W j l) M N s u (fun l => ∃ j < k, W j l) :=
      Spec.inputs head (fun _ ⟨j,hj,h⟩ => ⟨j,by omega,h⟩)
    have run := before.follow tail (fun l h => ⟨k,by omega,h⟩) (by
      rintro l ⟨j,hj,h⟩ hw
      exact hj.ne (disjoint j (by omega) k (by omega) l h hw))
    have eq : (fun l => (∃ j < k, W j l) ∨ W k l) = (fun l => ∃ j < k+1, W j l) := by
      funext l
      simp only [Nat.lt_succ_iff]
      exact propext ⟨by
        rintro (⟨j,hj,h⟩|e)
        · exact ⟨j,hj.le,h⟩
        · exact ⟨k,le_rfl,e⟩,by
        rintro ⟨j,hj,e⟩
        exact hj.lt_or_eq.elim (fun h => .inl ⟨j,h,e⟩) (fun h => .inr (h ▸ e))⟩
    rw [eq] at run
    exact ⟨v,run,hv⟩

end PtxSym.Block
