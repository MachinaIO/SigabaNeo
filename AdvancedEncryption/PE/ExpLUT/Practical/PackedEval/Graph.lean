import PE.ExpLUT.Practical.PackedEval.Lookup
import PE.ExpLUT.Practical.PackedEval.Branch

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
def parentsGrid (K : Pub) (qs : Queries) (root : Grid) : Grid := fun i lo j =>
  digitBranch K qs root 0 lo i 0 j

def children (K : Pub) (qs : Queries) (root : Grid) (hi : ℕ) :=
  digitBranch K qs (parentsGrid K qs root) 1 hi

def blank : Grid := fun _ _ _ => zero

def loLoop (K : Pub) (qs : Queries) (root : Grid) (s : ℕ) (state : Grid) (hi : ℕ) : Grid :=
  let src := children K qs root hi
  (List.range 16).foldl (fun out lo => lutAdd src lo s (lo+16*hi) out) state

def evaluateStep (K : Pub) (qs : Queries) (X : Grid) (s : ℕ) : Grid :=
  let root := branch K qs X s
  (List.range 16).foldl (loLoop K qs root s) blank

def engine (K : Pub) (qs : Queries) :=
  (List.range 2).foldl (evaluateStep K qs) (initial K qs)

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem parents_link (hc : Selects K qs r C) (hx : Linked X 0 r A) (hl : l<16) :
    Linked (parentsGrid K qs X) l r (routeStep K C 0 l A) :=
  digit_link hc hx (by decide : 0<2) hl

theorem children_link (hc : Selects K qs r C) (hx : Linked X 0 r A)
    (hl : l<16) (hh : k<16) :
    Linked (children K qs X k) l r (route K C A (l+16*k)) := by
  rw [route_eq K C A hl hh]
  exact digit_link hc (parents_link hc hx hl) (by decide) hh

theorem blank_link (r : ℕ) : Linked blank 0 r 0 := by
  intro i _ j _
  rw [want];split <;> exact spectrum_zero false

theorem fold_link {op : Grid → ℕ → Grid} {f : ℕ → State}
    {Y : Grid} {B : State} (hy : Linked Y 0 r B)
    (h : ∀ i < n, ∀ {Z D}, Linked Z 0 r D → Linked (op Z i) 0 r (D+f i)) :
    Linked ((List.range n).foldl op Y) 0 r (B + ∑ i : Fin n, f i) := by
  rw [sum_seq]
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero];exact hy
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Finset.sum_range_succ,
      ← add_assoc]
    exact h _ (Nat.lt_succ_self _) (ih (fun i hi => h i (by omega)))

def contribution (K : Pub) (C : Cipher) (A : State) (s : Fin date.depth) (e : ℕ) : State :=
  tableStep (route K C A e) s e

theorem sweep (hc : Selects K qs r C) (hx : Linked X 0 r A) (s : Fin date.depth) :
    Linked ((List.range 16).foldl (loLoop K qs X s) blank) 0 r
      (∑ e : Fin 256, contribution K C A s e) := by
  rw [← radix_sum,← zero_add (∑ h : Fin 16, ∑ l : Fin 16, contribution K C A s (l.val+16*h.val))]
  apply fold_link (blank_link _) (f := fun h => ∑ l : Fin 16, contribution K C A s (l.val+16*h))
  intro h hh Z D hz
  exact fold_link (op := fun out l => lutAdd (children K qs X h) l s (l+16*h) out)
    (f := fun l => contribution K C A s (l+16*h)) hz
    (fun l hl _ _ ho => lut_link s _ (children_link hc hx hl hh) ho)

def stepRef (K : Pub) (C : Cipher) (A : State) (s : Fin date.depth) : State :=
  let B := FinitePE.multiply K C (date.read s) A
  let Y := fun e : Fin calendar.W => route K C B e
  (fun i j => ∑ e, Compact.product calendar (Y e).1 (lut date s e) i j,
   fun j => ∑ e, Compact.product calendar (fun _ => (Y e).2) (lut date s e) 0 j)

theorem step_eq (K : Pub) (C : Cipher) (A : State) (s : Fin date.depth) :
    stepRef K C A s = ∑ e : Fin 256, contribution K C (FinitePE.multiply K C s A) s e := by
  apply Prod.ext
  · funext i j
    rw [Prod.fst_sum,Finset.sum_apply,Finset.sum_apply]
    rfl
  · funext j
    rw [Prod.snd_sum,Finset.sum_apply]
    rfl

theorem step_link (hc : Selects K qs r C) (hx : Linked X 0 r A) (s : Fin date.depth) :
    Linked (evaluateStep K qs X s) 0 r (stepRef K C A s) := by
  rw [step_eq]
  exact sweep hc (branch_root hc hx s.isLt) s

theorem engine_link (hc : Selects K qs r C) :
    Linked (engine K qs) 0 r (evaluate K C date) := by
  let s : Fin date.depth := ⟨0,by decide⟩
  let t : Fin date.depth := ⟨1,by decide⟩
  have ho : List.finRange date.depth = [s,t] := by rfl
  rw [evaluate,ho,engine,show List.range 2 = [0,1] by rfl]
  simp only [List.foldl_cons,List.foldl_nil]
  exact step_link hc (step_link hc (init_link hc 0) s) t

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
