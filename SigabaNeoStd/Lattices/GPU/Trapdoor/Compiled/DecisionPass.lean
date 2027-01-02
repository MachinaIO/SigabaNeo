import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRead

/-! # Scheduling consecutive decision planes across all eight warps -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp Pass

set_option maxRecDepth 28672
set_option maxHeartbeats 6500000


abbrev Id := CTA 1
abbrev zero : Fin 1 := 0

variable {m : Mode} {P : Machine Id} {R : WriteSet} {y : State Id} {M : Mem}
    {a n j x : ℕ} {v : ℕ → ℤ}

def warpValues (m : Mode) (a n j x : ℕ) (v : ℕ → ℤ) :=
  Pass.totals m.subtotal v (m.frame a n j x)

def exit (m : Mode) (a n j x : ℕ) (v : ℕ → ℤ) :=
  Pass.Reduced (n := 1) m.result v (m.finalFrame a n j x)

theorem publish (d : Device P m.code) (hj : j < 11)
    (first : j = 0 → ∀ c l, area c l → ¬ R l)
    (part : Pending P zero y R (fun _ => blank) y.mem m.subtotal.pc (warpValues m a n j x v))
    (snap : Snapshot 0 v M) :
    ∃ f : Files 1, Block.Spec P (blockOf zero) 2 R (area 0) y ⟨f,M⟩ ∧
      At zero ⟨f,M⟩ (m.atSite 216 199) (fun t => waiting m a n j x t.2.val) := by
  have pend : Pending P zero y R (fun _ => blank) y.mem
      (beforeStore m j) (warpValues m a n j x v) := by
    intro w
    obtain ⟨g,exec,step⟩ := part w
    refine ⟨g,exec,?_⟩
    intro t ht
    obtain ⟨z,p,hz⟩ := step t ht
    obtain ⟨u,q,hu⟩ := guard (R := blank) (M := y.mem) (N := y.mem) (d.code t) (d.window t) hj hz
    exact ⟨u,p.before q,hu⟩
  have store : Tail P zero y.mem M (m.atSite 210 194) (m.atSite 215 198)
      (warpValues m a n j x v) (waiting m a n j x) (fun t => share 0 t.2.val) :=
    fun t ht _ => write (d.code t) (d.window t) (d.localTable ht) snap t.2.isLt
  have bar : Barrier m.code (m.atSite 215 198) := by cases m <;> rfl
  have no : issued (fun _ => blank) zero = blank := by funext l;simp [issued,blank]
  rw [show m.atSite (α := ℕ) 216 199 = m.atSite 215 198 + 1 by cases m <;> rfl]
  unfold beforeStore at pend
  by_cases h : j = 0
  · rw [ite_eq_left h] at pend
    have free : Private R (fun _ : Id => blank) := by
      refine ⟨fun _ _ e => e.elim,fun _ _ _ e => e.elim,?_,fun _ _ _ _ => id⟩
      exact first h
    simpa only [no,blank,false_or] using! pend.sync d bar store (fun _ _ _ e => e.elim)
      (share_exact zero) (fun _ _ _ => share_free) (free.warps zero)
  · rw [ite_eq_right h] at pend
    have pre : Barrier m.code (m.atSite 209 193) := by cases m <;> rfl
    have free : Pass.Independent R (fun _ : Id => blank) :=
      ⟨fun _ _ e => e.elim,fun _ _ _ e => e.elim⟩
    rw [show m.atSite (α := ℕ) 210 194 = m.atSite 209 193 + 1 by cases m <;> rfl] at store
    simpa only [no,blank,false_or] using! pend.republish d free pre bar
      (by simp [issued,blank]) store

theorem plane {post : Id → Thread → Prop}
    (d : Device P m.code) (hj : j < 11) (first : j = 0 → ∀ c l, area c l → ¬ R l)
    (source : Ready P zero y R post)
    (enter : ∀ t, blockOf zero t → ∀ s, post t s →
      ∃ z, Lane P t R y.mem y.mem s z blank ∧
        Abs z m.partials.pc (liveAt m.partials (v t.2.val) (m.frame a n j x) t.2.val))
    (snap : Snapshot 0 v M) :
    ∃ f : Files 1, Block.Spec P (blockOf zero) 2 R (area 0) y ⟨f,M⟩ ∧
      Ready P zero ⟨f,M⟩ (area 0) (exit m a n j x v) := by
  have free : Pass.Independent R (fun _ : Id => blank) :=
    ⟨fun _ _ e => e.elim,fun _ _ _ e => e.elim⟩
  have p := source.reduce d free (by cases m <;> rfl : m.partials.saved = [])
    (by cases m <;> rfl : m.subtotal.saved = []) (m.firstTree a n j x) enter
  obtain ⟨f,r,h⟩ := publish d hj first p snap
  refine ⟨f,r,Pass.consume h d (by cases m <;> rfl : m.totals.saved = [])
    (by cases m <;> rfl : m.result.saved = []) (m.lastTree a n j x) ?_ ?_⟩
  · exact fun t ht hi _ => read (d.code t) (d.window t) (d.localTable ht) snap hi
  · intro t _ hi s hs
    obtain ⟨z,q,hz⟩ := selectWarp (M := M) (N := M) (R := blank) (d.code t) (d.window t)
      t.2.isLt hs
    rw [ite_eq_right hi] at hz
    exact ⟨z,q,hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
