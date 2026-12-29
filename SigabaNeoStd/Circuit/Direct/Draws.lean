import SigabaNeoStd.Circuit.Direct.Requests

/-! Draws consume one reply per bit. Keep the enumeration used by
`ProbComp.uniform Bool` explicit, including the interpretation of each reply. -/
namespace SigabaNeo.Circuit.Direct
open Cslib
set_option autoImplicit false
variable {ops : Nat}

noncomputable def coinValue (i : Fin 2) : Bool :=
  (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)

def coinFrames (rs : List (Fin 2)) := rs.map fun i => reply (.inl 1 : Query 0) i

theorem draw_sequence (d : Driver) (h : List (List Bool)) (n : Nat)
    (k : List Bool → Process ops)
    (draws : ∀ rs : List (Fin 2), rs.length < n →
      d.Emits (h ++ coinFrames rs) (.inr (.inl 1) : Event ops))
    (finish : ∀ rs : List (Fin 2), rs.length = n →
      d.controller.Executes (h ++ coinFrames rs) (k (rs.map coinValue))) :
    d.controller.Executes h (ProbOracleComp.sample (Program.coins n) >>= k) := by
  induction n generalizing h k with
  | zero =>
    simpa [coinFrames,Ops.coins_zero,ProbOracleComp.sample_pure] using finish [] rfl
  | succ n ih =>
    have hc : Program.coins (n + 1) =
        ProbComp.uniform Bool >>= fun b => Program.coins n >>= fun bs => pure (b :: bs) := by
      simp [Program.coins, List.replicate_succ, List.mapM_cons]
    rw [hc,ProbOracleComp.sample_bind,bind_assoc]
    have eq (f : Bool → Process ops) : (ProbOracleComp.sample (ProbComp.uniform Bool) >>= f) =
        .liftBind (.inl 1 : Query ops) (fun i => f (coinValue i)) := rfl
    rw [eq]
    refine Driver.ask ?_ ?_
    · simpa [coinFrames] using draws [] (Nat.succ_pos _)
    intro i
    simp only [ProbOracleComp.sample_bind,ProbOracleComp.sample_pure,bind_assoc,pure_bind]
    apply ih
    · intro rs hr
      rw [List.append_assoc,List.singleton_append]
      exact draws (i :: rs) (by simp [hr])
    · intro rs hr
      rw [List.append_assoc,List.singleton_append]
      exact finish (i :: rs) (by simp [hr])

end SigabaNeo.Circuit.Direct
