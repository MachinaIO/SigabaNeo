import PE.ExpLUT.Practical.CircuitUniformDissect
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

namespace View
variable (V : View p α) {x : List Bool}
def Seen (t j : ℕ) (x : List Bool) : Prop := ∃ i, i < j ∧ V.last t i x

theorem trace (l : x.length = (scan h V).size t) (j : ℕ) (b : j ≤ t)
    (ne : walk h V t x j ≠ []) :
    (Scan.done (walk h V t x j) ↔ V.Seen t j x) ∧
    (0 < j → ∃ a, V.headBits x = V.code.code.enc a) ∧
    ∀ i, i < j → ∃ r, V.isRow t i x r ∧ (V.Seen t i x → r = blank h) := by
  induction j with
  | zero =>
    have a : Scan.done (walk h V t x 0) = false := rfl
    simp [a,Seen]
  | succ j ih =>
    rw [walk_step] at ne ⊢
    obtain ⟨u,v,⟨r,g,w⟩,e⟩ := previous h V l b ne
    obtain ⟨f,_,d⟩ := ih (by omega) u
    refine ⟨?_,fun _ => v,?_⟩
    · rw [e,f]
      constructor
      · rintro (⟨i,l,h⟩|h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨j,by omega,h⟩
      · rintro ⟨i,l,h⟩
        by_cases k : i = j
        · exact Or.inr (k ▸ h)
        · exact Or.inl ⟨i,by omega,h⟩
    · intro i hi
      by_cases k : i = j
      · subst i; exact ⟨r,g,fun m => w (f.mpr m)⟩
      exact d _ (by omega)

theorem accepted (u : Scan.done ((scan h V).filter (pass h V) t x)) :
    ∃ a F, x = (V.external t).code.enc (a,F) := by
  unfold Scan.filter at u
  split at u
  · rename_i l
    change Scan.done (walk h V t x t) at u
    have ne : walk h V t x t ≠ [] := by intro e; rw [e] at u; contradiction
    obtain ⟨f,g,w⟩ := trace h V l t le_rfl ne
    obtain ⟨j,hj,m⟩ := f.mp u
    obtain ⟨a,ha⟩ := g (by omega)
    choose r hr hz using w
    let F : ProgramAt p t := ⟨j+1,Nat.succ_pos _,hj,
      fun i => (r i.val (i.isLt.trans_le hj)).1,fun i => (r i.val (i.isLt.trans_le hj)).2⟩
    have s (i : Fin t) : readRow h F i = r i.val i.isLt := by
      by_cases q : i.val < j+1
      · rw [readRow,dite_eq_left (show i.val < F.depth from q)]
      · rw [readRow,dite_eq_right (show ¬i.val < F.depth from q)]
        exact (hz _ _ ⟨j,by omega,m⟩).symm
    refine ⟨a,F,reconstruct h V l ⟨ha,of_decide_eq_true m,?_,?_⟩⟩
    · intro i; rw [s]; exact (hr _ _).1
    · intro i; rw [s]; exact (hr _ _).2
  · contradiction

end View
end ExpLUTSaved.Uniform.Depth
