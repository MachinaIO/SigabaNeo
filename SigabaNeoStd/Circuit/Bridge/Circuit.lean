import SigabaNeoStd.Circuit.Bridge.Views

/-! Compile a circuit in dependency order, allocating a fresh cell for each NAND.
The random input is sliced once in the order prescribed by Circuit.run. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {Γ Δ : List Ty}

abbrev Fragment (Γ Δ : List Ty) := Links Γ → Route → Build (Links Δ)

def repeatBody (body : Fragment Γ Γ) (c : Nat) (p : Links Γ) (coins : Route) :
    Nat → Build (Links Γ)
  | 0 => give p
  | n+1 => next (repeatBody body c p coins n) fun r => body r (offset coins (n*c))

def circuit : {Γ Δ : List Ty} → Circuit Γ Δ → Fragment Γ Δ
  | _,_,.ret ys,p,_ => give (ys.map fun _ => view p)
  | _,_,.bind op g,p,r =>
      next (operation p (offset r 0) op) fun q => circuit g (.cons q p) (offset r op.coins)
  | _,_,.seq a b,p,r =>
      next (circuit a p (offset r 0)) fun q => circuit b q (offset r a.coins)
  | _,_,.parallel a b,p,r =>
      next (circuit a p (offset r 0)) fun q => finish (circuit b p (offset r a.coins)) q.append
  | _,_,.loop n g,p,r => repeatBody (circuit g) g.coins p r n

def Compiles (g : Circuit Γ Δ) :=
  ∀ {s : Nat} {x : Bus} {p : Links Γ} {ρ : Env Γ} {c : Route} {r : BitVec g.coins},
    Wired s x p ρ → Word s x c r →
    Produces (circuit g p c) s x g.work (fun q t y => Wired t y q (g.run ρ r))

theorem repeatBody_correct {g : Circuit Γ Γ} (h : Compiles g)
    {s m : Nat} {x : Bus} {p : Links Γ} {ρ : Env Γ} {c : Route} {r : BitVec m}
    (hp : Wired s x p ρ) (hr : Word s x c r) (n : Nat) (hn : n*g.coins ≤ m) :
    Produces (repeatBody (circuit g) g.coins p c n) s x (n*g.work) (fun q t y => Wired t y q
      ((List.range n).foldl (fun acc i => g.run acc (r.extractLsb' (i*g.coins) g.coins)) ρ)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Produces.give hp
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    rw [repeatBody,Nat.succ_mul,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    apply (ih (by omega)).next
    intro _ _ _ e hq
    exact h hq ((hr.part _ _ hn).later e)

theorem circuit_correct (g : Circuit Γ Δ) : Compiles g := by
  induction g <;> intro s x p ρ c r hp hr
  case ret ys => exact Produces.give (views_correct hp ys)
  case bind op g ih =>
    rw [circuit,Circuit.work,Circuit.run]
    apply (operation_correct hp op (hr.part 0 op.coins (by rw [Circuit.coins]; omega))).next
    intro q t y e hq
    exact ih (Wired.cons hq (hp.later e)) ((hr.part _ _ (by rw [Circuit.coins]; omega)).later e)
  case seq a b ia ib =>
    rw [circuit,Circuit.work,Circuit.run]
    apply (ia hp (hr.part 0 a.coins (by rw [Circuit.coins]; omega))).next
    intro q t y e hq
    exact ib hq ((hr.part _ _ (by rw [Circuit.coins]; omega)).later e)
  case parallel a b ia ib =>
    rw [circuit,Circuit.work,Circuit.run]
    apply (ia hp (hr.part 0 a.coins (by rw [Circuit.coins]; omega))).next
    intro q t y e hq
    apply (ib (hp.later e) ((hr.part a.coins b.coins (by rw [Circuit.coins]; omega)).later e)).finish
    intro _ _ _ e' hb
    exact Wired.append (hq.later e') hb
  case loop n g ih =>
    exact repeatBody_correct ih hp hr n le_rfl

end SigabaNeo.Fixed.Compilation
