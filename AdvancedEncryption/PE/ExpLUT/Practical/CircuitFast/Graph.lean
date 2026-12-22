import PE.ExpLUT.Practical.CircuitFast.Tree

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open Std.Sat CoinLoader.Gates
open ExpLUTSaved.Recipe
abbrev Graph := AIG BVBit
variable (g : Graph)

def cell (i : ℕ) : Fin (g.decls.size+1) := ⟨i%(g.decls.size+1),Nat.mod_lt _ (by omega)⟩

def wire (i : ℕ) : Recipe.Source g.decls.size := ⟨cell g i,none⟩

def issue (i : Fin g.decls.size) : Recipe.Step g.decls.size :=
  let dst := cell g i.val
  match g.decls[i.val] with
  | .false => ⟨wire g i,wire g i,table (fun _ _ => false),dst⟩
  | .atom _ => ⟨wire g i,wire g i,table (fun a _ => a),dst⟩
  | .gate l r => ⟨wire g l.gate,wire g r.gate,
      table (fun a b => xor a l.invert && xor b r.invert),dst⟩

def stepBit (st : Store) (z : Recipe.Step n) :=
  z.fn.apply (z.a.read (st.mem z.a.addr.val)) (z.b.read (st.mem z.b.addr.val))

theorem write (st : Store) (z : Recipe.Step n) :
    let t := (Recipe.triple z).foldl (evalGate []) st
    t.out = st.out ∧ t.mem = Function.update st.mem z.dst.val (some (stepBit st z)) :=
  ⟨by simp [Recipe.triple,Recipe.load,evalGate,update],rfl⟩

def signals (σ : BVExpr.Assignment) (i : ℕ) (h : i < g.decls.size) :=
  AIG.denote.go i g.decls σ.toAIGAssignment h g.hdag

def init (σ : BVExpr.Assignment) (st : Store) :=
  ∀ (j : ℕ) (h : j < g.decls.size) (x : BVBit), g.decls[j] = .atom x →
    st.mem j = some (σ.toAIGAssignment x)

def ready (σ : BVExpr.Assignment) (st : Store) (i : ℕ) :=
  ∀ (j : ℕ) (h : j < g.decls.size), j < i → st.mem j = some (signals g σ j h)

theorem wire_ok (st : Store) {i : ℕ} (h : i < g.decls.size) :
    (wire g i).read (st.mem (wire g i).addr.val) = (st.mem i).getD false := by
  simp [wire,cell,Recipe.Source.read,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt h)]

theorem issue_ok (σ : BVExpr.Assignment) (i : Fin g.decls.size) (st : Store)
    (a : ∀ x, g.decls[i.val] = .atom x → st.mem i.val = some (σ.toAIGAssignment x))
    (b : ready g σ st i.val) :
    stepBit st (issue g i) = signals g σ i.val i.isLt := by
  unfold signals
  rw [AIG.denote.go]
  split
  · rename_i e
    simp only [issue,e,stepBit,table_ok]
  · rename_i x e
    simp only [issue,e,stepBit,table_ok,wire_ok g st i.isLt,a x e,Option.getD_some]
  · rename_i l r e
    obtain ⟨hl,hr⟩ := g.hdag i.isLt e
    have l' := hl.trans i.isLt
    have r' := hr.trans i.isLt
    simp only [issue,e,stepBit,table_ok,wire_ok g st l',wire_ok g st r',b _ l' hl,b _ r' hr,Option.getD_some]
    rfl

theorem dst_ok (i : Fin g.decls.size) : (issue g i).dst.val = i.val := by
  unfold issue
  split <;> exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)

def code : (m : ℕ) → m ≤ g.decls.size → List (Gate (g.decls.size+1))
  | 0,_ => []
  | k+1,h => code k (by omega) ++ Recipe.triple (issue g ⟨k,h⟩)

theorem code_length (h : m ≤ g.decls.size) : (code g m h).length = m*3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [code,List.length_append,ih,Nat.succ_mul]; rfl

theorem sweep (σ : BVExpr.Assignment) (st : Store) (a : init g σ st) (h : m ≤ g.decls.size) :
    let y := (code g m h).foldl (evalGate []) st
    y.out = st.out ∧ ready g σ y m ∧ ∀ j : ℕ, m ≤ j → y.mem j = st.mem j := by
  induction m with
  | zero =>
    exact ⟨rfl,fun j _ hj => False.elim (Nat.not_lt_zero j hj),fun _ _ => rfl⟩
  | succ m ih =>
    let j : Fin g.decls.size := ⟨m,h⟩
    let s := (code g m (by omega)).foldl (evalGate []) st
    obtain ⟨e,b,c⟩ := ih (by omega)
    have q := write s (issue g j)
    have y := issue_ok g σ j s (fun x r => (c m le_rfl).trans (a _ h _ r)) b
    rw [code,List.foldl_append]
    refine ⟨q.1.trans e,?_,?_⟩
    · intro i hi l
      rw [q.2,dst_ok]
      by_cases z : i=m
      · subst i
        rw [show j.val = m from rfl,Function.update_self,y]
      rw [Function.update_of_ne (by dsimp [j];omega)]
      exact b i hi (by omega)
    · intro i hi
      rw [q.2,dst_ok,Function.update_of_ne (by dsimp [j];omega)]
      exact c i (by omega)

end
end ExpLUTSaved.KeyNet.Fast.Emit
