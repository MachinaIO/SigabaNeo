import PE.ExpLUT.FFTRelease

/-! # Joining intervals of the same physical loop -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

open Sweep (oldCount newCount changeLevel)
variable {op body : Node} {w : Bank D} {m n l : ℕ}

def Path (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (body : Node)
    (m : ℕ) (s : Bank D) (n : ℕ) (t : Bank D) :=
  m ≤ n ∧ ∃ f : ℕ → Bank D, f m = s ∧ f n = t ∧
    ∀ j, m ≤ j → j < n → Runs D κ p (bindVar e "epoch" j) body (f j) (f (j+1))

theorem Path.refl : Path D κ p e body m s m s :=
  ⟨le_rfl,fun _ => s,rfl,rfl,by intro j hj hk; omega⟩

theorem Path.append (a : Path D κ p e body m s n t)
    (b : Path D κ p e body n t l w) : Path D κ p e body m s l w := by
  obtain ⟨hm,f,fm,fn,hf⟩ := a
  obtain ⟨hn,g,gn,gl,hg⟩ := b
  refine ⟨hm.trans hn,fun j => if j ≤ n then f j else g j,by simp [hm,fm],?_,?_⟩
  · by_cases he : l ≤ n
    · have : l = n := by omega
      subst l
      simp [fn,← gn,gl]
    · simp [he,gl]
  intro j hj hk
  by_cases h : j < n
  · simp only [ite_eq_left h.le,ite_eq_left (show j+1 ≤ n from h)]
    exact hf j hj h
  have eq : (if j ≤ n then f j else g j) = g j := by
    split
    · have : j = n := by omega
      rw [this,fn,gn]
    · rfl
  simp only [eq,ite_eq_right (show ¬j+1 ≤ n by omega)]
  exact hg j (by omega) hk

theorem Path.step (a : Path D κ p e body m s n t)
    (b : Runs D κ p (bindVar e "epoch" n) body t w) : Path D κ p e body m s (n+1) w := by
  apply a.append
  refine ⟨by omega,fun j => if j = n then t else w,by simp,by simp,?_⟩
  intro j hj hk
  have : j = n := by omega
  subst j
  simpa using b

theorem Path.run (h : Bounds D p e r R v) (a : Path D κ p e body 0 s (limit r) t) :
    Runs D κ p e (.loop "epoch" ticks body) s t := by
  obtain ⟨_,f,h0,ht,hf⟩ := a
  rw [← h0,← ht]
  exact Runs.loop (ticks_eval h) (fun j hj => hf j (Nat.zero_le _) hj)

theorem idle (side : Bool) (ending : EndSpec D κ p r R v inv op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hm : m ≤ n) (hn : n ≤ limit r)
    (deg : ∀ i, m ≤ i → i < n → (code r inv i).degree = 3) :
    ∃ t, Path D κ p e (roundNode inv side op) m s n t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧ Saved side t (2^R) (s (channel side)) := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨s,.refl,q,rfl,entire _ _⟩
  | succ k hk ih =>
    obtain ⟨b,rb,qb,kb,xb⟩ := ih (by omega) (fun i a b => deg i a (by omega))
    let z : Shape := ⟨3,5,1⟩
    have slot : code r inv k = ⟨z.e,(code r inv k).row⟩ := by
      rw [show z.e = (code r inv k).degree from (deg k hk (by omega)).symm]
    obtain ⟨t,rt,qt,kt,xt⟩ := round_run ending (h.bind "epoch" k) alloc hn
      (by simp [bindVar]) slot qb xb (fun _ => false) (fun _ => 0)
    exact ⟨t,rb.step rt,qt,kt.trans kb,by simpa only [pulse,z,ite_true] using xt⟩

theorem tier_run (ending : EndSpec D κ p r R v inv op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hg : 4 ≤ g.e) (hr : g.e+3 ≤ R)
    (hp : 8*g.cells ≤ 2^R) (hc : g.child.cells ≤ FlatTree.width r)
    (hn : m+rows g ≤ limit r)
    (atRow : ∀ j < rows g, code r inv (m+j) = ⟨g.e,j⟩)
    (hx : Saved side s (oldCount inv g) x) :
    ∃ t, Path D κ p e (roundNode inv side op) m s (m+rows g) t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧
      Saved side t (newCount inv g) (changeLevel D r inv g x) := by
  let z := s (channel side)
  have walk (i : ℕ) (hi : i ≤ rows g) :
      ∃ t, Path D κ p e (roundNode inv side op) m s (m+i) t ∧ Ready t r R ∧
        t (channel (!side)) = s (channel (!side)) ∧
        Saved side t (2^R) (partialData R inv g z i) := by
    induction i with
    | zero =>
      rw [partial_zero]
      exact ⟨s,.refl,q,rfl,entire _ _⟩
    | succ k ih =>
      obtain ⟨b,rb,qb,kb,xb⟩ := ih (by omega)
      let a := accumulated R inv g z k
      obtain ⟨t,rt,qt,kt,xt⟩ := round_run ending (h.bind "epoch" (m+k)) alloc
        (i := m+k) (by omega) (by simp [bindVar]) (atRow k hi) qb xb a.1.1 a.2
      rw [partial_succ inv hg hi] at xt
      exact ⟨t,rb.step rt,qt,kt.trans kb,xt⟩
  obtain ⟨t,rt,qt,kt,xt⟩ := walk (rows g) le_rfl
  rw [partial_last] at xt
  have valid := finish_correct inv hr hp hc hx
  have width : FlatTree.width r ≤ 2^R := by have := h.active; omega
  have cap : newCount inv g ≤ 2^R := by
    cases inv <;> simp [newCount,oldCount] <;> omega
  refine ⟨t,rt,qt,kt,?_⟩
  intro j hj
  exact (xt j (hj.trans_le cap)).trans (by simpa using valid j hj)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
