import SigabaNeo.Trusted.Circuit.Plan
import SigabaNeoStd.Circuit.Ops.Words

/-! Extensional simulation with a postcondition. In particular a step
cannot discard a random draw or a query just because its result is ignored. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib
set_option autoImplicit false
abbrev Exec (ops : Nat) := OptionT (ProbOracleComp (Program.Spec ops))
abbrev Tree (ops : Nat) := ProbOracleComp (Program.Spec ops) (List Bool)
variable {ops : Nat} {α β : Type}

noncomputable def finish (p : Exec ops α) (k : α → Tree ops) : Tree ops :=
  p.run >>= fun | none => pure [] | some y => k y

@[simp] theorem finish_pure (a : α) (k : α → Tree ops) :
    finish (pure a) k = k a := by simp [finish]

@[simp] theorem finish_failure (k : α → Tree ops) :
    finish failure k = .pure [] := by simp [finish]

theorem finish_bind (p : Exec ops α) (f : α → Exec ops β) (k : β → Tree ops) :
    finish (p >>= f) k = finish p (fun v => finish (f v) k) := by
  simp only [finish,OptionT.run_bind,Option.elimM,bind_assoc]
  congr 1
  funext a
  cases a <;> simp

@[simp] theorem finish_lift (p : ProbOracleComp (Program.Spec ops) α) (k : α → Tree ops) :
    finish (OptionT.lift p) k = p >>= k := by simp [finish,OptionT.lift]

theorem failure_bind (f : α → Exec ops β) : (failure >>= f) = failure := by
  apply OptionT.ext
  simp

def Related (P : α → Prop) (x y : Exec ops α) : Prop :=
  ∀ u v : α → Tree ops, (∀ a, P a → u a = v a) → finish x u = finish y v

namespace Related

variable {P : α → Prop} {Q : β → Prop} {x y : Exec ops α}

theorem ret {a : α} (h : P a) : Related (ops := ops) P (pure a) (pure a) :=
  fun _ _ e => by rw [finish_pure,finish_pure,e a h]

theorem fail : Related (ops := ops) P failure failure :=
  fun _ _ _ => by rw [finish_failure,finish_failure]

theorem bind {f g : α → Exec ops β} (h : Related P x y)
    (k : ∀ a, P a → Related Q (f a) (g a)) : Related Q (x >>= f) (y >>= g) := by
  intro u v e
  rw [finish_bind,finish_bind]
  exact h _ _ fun a ha => k a ha _ _ e

theorem imp {P' : α → Prop} (h : Related P x y) (e : ∀ a, P a → P' a) : Related P' x y :=
  fun u v k => h u v fun a ha => k a (e a ha)

theorem mapM {f : β → Exec ops α} {l : List β} {R : β → α → Prop}
    (h : ∀ b ∈ l, Related (R b) (f b) (f b)) :
    Related (List.Forall₂ R l) (l.mapM f) (l.mapM f) := by
  induction l with
  | nil => exact ret .nil
  | cons b l ih =>
    rw [List.mapM_cons]
    refine (h b List.mem_cons_self).bind (fun a ha => ?_)
    refine (ih (fun c hc => h c (List.mem_cons_of_mem _ hc))).bind (fun as hl => ?_)
    exact ret (.cons ha hl)

theorem foldlM {l : List β} {f g : α → β → Exec ops α} (a : α) (ha : P a)
    (h : ∀ b ∈ l, ∀ s, P s → Related P (f s b) (g s b)) :
    Related P (l.foldlM f a) (l.foldlM g a) := by
  induction l generalizing a with
  | nil => exact ret ha
  | cons b l ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact (h b List.mem_cons_self a ha).bind fun a' h' =>
      ih a' h' fun c hc => h c (List.mem_cons_of_mem _ hc)

private theorem sample_eq (n : Nat) (u v : List Bool → Tree ops)
    (h : ∀ cs : List Bool, cs.length = n → u cs = v cs) :
    (ProbOracleComp.sample (Program.coins n) >>= u) =
      (ProbOracleComp.sample (Program.coins n) >>= v) := by
  induction n generalizing u v with
  | zero => simp [ProbOracleComp.sample_pure,h [] rfl]
  | succ n ih =>
    have hc : Program.coins (n+1) =
        ProbComp.uniform Bool >>= fun b => Program.coins n >>= fun bs => pure (b :: bs) := by
      simp [Program.coins,List.replicate_succ,List.mapM_cons]
    simp only [hc,ProbOracleComp.sample_bind,ProbOracleComp.sample_pure,bind_assoc,pure_bind]
    congr 1
    funext b
    exact ih _ _ (fun cs hc => h _ (by simp [hc]))

theorem coins (n : Nat) : Related (ops := ops) (fun cs : List Bool => cs.length = n)
    (Program.handler.coins n) (Program.handler.coins n) := by
  intro u v e
  simp only [Program.handler]
  rw [finish_lift,finish_lift]
  exact sample_eq n u v e

end Related
end SigabaNeo.Circuit.Direct.Compiler
