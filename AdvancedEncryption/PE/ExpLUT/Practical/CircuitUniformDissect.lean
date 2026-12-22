import PE.ExpLUT.Practical.CircuitUniformForward
/-! A surviving record certifies the public prefix, the exact row
including its padding, and the previous accumulator. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

theorem unpair {x y z w : List Bool} (h : x ++ y = z ++ w) (l : x.length = z.length) :
    x = z ∧ y = w := by
  have e : x = z := (cut_first _ _ l).symm.trans
    ((congrArg (fun s => cut s 0 z.length) h).trans (cut_first _ _ rfl))
  subst x
  exact ⟨rfl,List.append_cancel_left h⟩

namespace View
variable (V : View p α) {x y : List Bool}

def isRow (t i : ℕ) (x : List Bool) (r : Row p) : Prop :=
  V.getCol t i x = (field p.ell).code.enc r.1 ∧
  V.getRow t i x = ((field p.w).vec p.W).code.enc r.2

theorem unpack (l : x.length = (scan h V).size t) (hi : i < t) (u : Record p α)
    (e : (scan h V).arg x t i y = (fieldsCode h V).code.enc u) :
    V.headBits x = V.code.code.enc u.1 ∧ u.2.2.1 = V.last t i x ∧
    V.isRow t i x u.2.2.2.1 ∧ y = (regCode h).code.enc u.2.2.2.2 := by
  obtain ⟨a,b,c⟩ := (scan h V).positions hi
  rw [concat] at e
  change _ = V.code.code.enc u.1 ++ (u.2.1 :: u.2.2.1 ::
    (((field p.ell).code.enc u.2.2.2.1.1 ++ ((field p.w).vec p.W).code.enc u.2.2.2.1.2) ++
     (regCode h).code.enc u.2.2.2.2)) at e
  have len : (V.headBits x).length = V.code.bits :=
    cut_len _ (show 0+(scan h V).fixed ≤ x.length by omega)
  obtain ⟨k,d⟩ := unpair e (len.trans (V.code.code.length _).symm)
  obtain ⟨_,d⟩ := List.cons.inj d
  obtain ⟨u₁,d⟩ := List.cons.inj d
  rw [List.append_assoc,List.append_assoc] at d
  have l₁ : (V.getCol t i x).length = (field p.ell).bits :=
    cut_len _ (a.trans_eq l.symm)
  have l₂ : (V.getRow t i x).length = ((field p.w).vec p.W).bits :=
    cut_len _ (b.trans_eq l.symm)
  obtain ⟨f,d⟩ := unpair d (l₁.trans ((field p.ell).code.length _).symm)
  obtain ⟨g,j⟩ := unpair d (l₂.trans (((field p.w).vec p.W).code.length _).symm)
  exact ⟨k,u₁.symm,⟨f,g⟩,j⟩

theorem previous (l : x.length = (scan h V).size t) (hi : i < t)
    (survives : (scan h V).act (pass h V) x t y i ≠ []) :
    y ≠ [] ∧ (∃ a, V.headBits x = V.code.code.enc a) ∧
      (∃ r, V.isRow t i x r ∧ (Scan.done y → r = blank h)) ∧
      (Scan.done ((scan h V).act (pass h V) x t y i) ↔ Scan.done y ∨ V.last t i x) := by
  have ne : y ≠ [] := by intro g; exact survives (by simp [g,Scan.act])
  rw [Scan.act,ite_eq_right ne] at survives ⊢
  unfold pass FinitePE.stage at survives ⊢
  dsimp only at survives ⊢
  cases e : (fieldsCode h V).get ((scan h V).arg x t i y) with
  | none => rw [e] at survives; exact (survives rfl).elim
  | some u =>
    obtain ⟨a,b,c,d⟩ := unpack h V l hi u ((get_some _ _ _).mp e).symm
    rw [e] at survives
    simp only [Option.bind,call] at survives ⊢
    split at survives
    · rename_i ok
      refine ⟨ne,⟨_,a⟩,⟨_,c,?_⟩,?_⟩
      · rw [d]
        change Scan.done (u.2.2.2.2.1 :: _) → _
        simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
        rcases ok with on|eq
        · rw [on]; simp [Scan.done]
        · exact fun _ => (rowCode p).code.inj eq
      · rw [ite_eq_left ok,d]
        change Scan.done ((u.2.2.2.2.1 && !u.2.2.1) :: _) ↔ Scan.done (u.2.2.2.2.1 :: _) ∨ _
        rw [b]
        cases u.2.2.2.2.1 <;> cases V.last t i x <;> simp [Scan.done]
    · exact (survives rfl).elim

end View
end ExpLUTSaved.Uniform.Depth
