import SigabaNeoStd.Circuit.Bridge.Net

/-! Compile views, literal bits, random wires and NAND nodes. Views allocate no cells. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {Γ Δ : List Ty} {u : Ty} {a : WireTy} {s t n : Nat} {x y : Bus}

abbrev Links := Bundle (fun _ => Route)

def Wired (s : Nat) (x : Bus) (p : Links Γ) (ρ : Env Γ) :=
  ∀ {u : Ty} (j : Ref Γ u), Word s x (p.get j) (ρ.get j).data

variable {p : Links Γ} {ρ : Env Γ}

theorem Wired.nil (s : Nat) (x : Bus) : Wired s x .nil .nil := by
  intro u j
  cases j

theorem Wired.later (h : Wired s x p ρ) (e : Extends s x t y) :
    Wired t y p ρ := fun j => (h j).later e

theorem Wired.cons {q : Route} {v : Val u} (hv : Word s x q v.data) (h : Wired s x p ρ) :
    Wired s x (.cons q p) (.cons v ρ) := by
  intro u j
  cases j with
  | here => exact hv
  | prev j => exact h j

theorem Wired.append {q : Links Δ} {σ : Env Δ} (h : Wired s x p ρ) (k : Wired s x q σ) :
    Wired s x (p.append q) (ρ.append σ) := by
  induction p with
  | nil => cases ρ; exact k
  | cons r rs ih =>
    cases ρ with
    | cons v vs =>
      exact Wired.cons (h .here) (ih (fun j => h (.prev j)))

def offset (p : Route) (k : Nat) : Route := fun i => p (k+i)

theorem Word.part {q : Route} {v : BitVec n} (h : Word s x q v) (k m : Nat) (l : k+m ≤ n) :
    Word s x (offset q k) (v.extractLsb' k m) := by
  intro i hi
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and]
  exact h _ (by omega)

def view (p : Links Γ) : {u : Ty} → View Γ u → Route
  | _,.wire j => p.get j
  | _,.cast v _ => view p v
  | _,.slice v k _ _ => offset (view p v) k
  | _,.concat (l:=l) hi lo => append l.n (view p lo) (view p hi)
  | _,.zext (w:=w) v _ _ => padded (view p v) w.n
  | _,.sext (w:=w) v _ _ => fun i => view p v (if i<w.n then i else w.n-1)

theorem Word.concat {m : Nat} {a b : Route} {v : BitVec m} {w : BitVec n}
    (h : Word s x a v) (k : Word s x b w) : Word s x (append n b a) (v ++ w) := by
  intro i hi
  rw [append,BitVec.getLsbD_append]
  split
  · exact k _ (by assumption)
  · exact h _ (by omega)

theorem Word.extend {m : Nat} {a : Route} {v : BitVec n} (h : Word s x a v) (ge : n ≤ m) :
    Word s x (padded a n) (v.setWidth' ge) := by
  intro i _
  rw [BitVec.getLsbD_setWidth']
  exact padded_bit h i

theorem Word.signed {a : Route} {v : BitVec n} (h : Word s x a v) (pos : 0<n) (m : Nat) :
    Word s x (fun i => a (if i<n then i else n-1)) (v.signExtend m) := by
  intro i hi
  change Bit s x (a (if i<n then i else n-1)) _
  rw [BitVec.getLsbD_signExtend,decide_eq_true hi,Bool.true_and]
  split
  · exact h _ (by assumption)
  · rw [BitVec.msb_eq_getLsbD_last]
    exact h _ (Nat.sub_lt pos Nat.zero_lt_one)

theorem view_correct (h : Wired s x p ρ) (v : View Γ u) : Word s x (view p v) (v.eval ρ).data := by
  induction v with
  | wire j => exact h j
  | cast v eq ih =>
    intro i hi
    rw [View.eval,view,BitVec.getLsbD_cast]
    exact ih _ (eq.symm ▸ hi)
  | slice v k m bound ih => exact ih.part k m.n bound
  | concat _ _ ih il => exact ih.concat il
  | zext _ _ hz ih => exact ih.extend hz
  | @sext w _ m _ ih => exact ih.signed w.pos m.n

def sources (p : Links Γ) : {a : WireTy} → Sources Γ a → Layout a
  | _,.word v => view p v
  | _,.bit v => view p v 0
  | _,.pair f g => (sources p f,sources p g)

theorem sources_correct (h : Wired s x p ρ) (f : Sources Γ a) :
    Matches (a:=a) s x (sources p f) (f.eval ρ) := by
  induction f with
  | word v => exact view_correct h v
  | bit v =>
    change Bit s x _ (v.eval ρ).data.msb
    rw [BitVec.msb_eq_getLsbD_last]
    exact view_correct h v 0 Nat.zero_lt_one
  | pair _ _ ih ik => exact ⟨ih,ik⟩

def operation (p : Links Γ) (coins : Route) : {u : Ty} → Op Γ u → Build Route
  | _,.const v => give fun i => .lit (v.data.getLsbD i)
  | _,.uniformBits _ => give coins
  | _,.circuit f g => net g (sources p f)

theorem operation_correct (h : Wired s x p ρ) (o : Op Γ u) {coins : Route} {r : BitVec o.coins}
    (hr : Word s x coins r) :
    Produces (operation p coins o) s x o.work (fun q t y => Word t y q (o.eval ρ r).data) := by
  cases o with
  | const v => exact Produces.give fun _ _ => Bit.lit _ _ _
  | uniformBits _ => exact Produces.give hr
  | circuit f g => exact net_correct g _ _ (sources_correct h f)

theorem views_correct (h : Wired s x p ρ) (vs : Bundle (View Γ) Δ) :
    Wired s x (vs.map fun _ => view p) (vs.map fun _ v => v.eval ρ) := by
  induction vs with
  | nil => exact Wired.nil _ _
  | cons v _ ih => exact Wired.cons (view_correct h v) ih

end SigabaNeo.Fixed.Compilation
