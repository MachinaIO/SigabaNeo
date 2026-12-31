import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpPass

/-!
# Reading the published values and summing them in warp zero
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp
open Refill (Saved liveAt)

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {c : Fin n}
    {x : State (CTA n)} {N : Mem} {R : WriteSet} {W : CTA n → WriteSet}
    {a b : Stage} {ρ : Saved} {v : ℕ → ℤ} {pc : ℕ} {σ : ℕ → SymRegs}

/-- Only thread zero needs the full reduction. The other threads reach
the continuation with whatever value their own path computed. -/
def Reduced (b : Stage) (v : ℕ → ℤ) (ρ : Saved) (t : CTA n) (s : Thread) :=
  ∃ z, Abs s b.pc (liveAt b z ρ t.2.val) ∧ (t.2.val = 0 → z = Reduction.block v)

theorem consume (h : At c x pc (fun t => σ t.2.val)) (dev : Device P C)
    (ha : a.saved = []) (hb : b.saved = []) (tree : Path C (Refill.bank ρ 0) a b 3)
    (read : ∀ t, blockOf c t → t.2.val < 32 → ∀ s, Abs s pc (σ t.2.val) →
      ∃ z, Lane P t (area c) x.mem x.mem s z blank ∧
        Abs z a.pc (liveAt a (Reduction.totals v t.2.val) ρ t.2.val))
    (other : ∀ t, blockOf c t → ¬t.2.val < 32 → ∀ s, Abs s pc (σ t.2.val) →
      ∃ z, Lane P t blank x.mem x.mem s z blank ∧ Abs z b.pc (liveAt b 0 ρ t.2.val)) :
    Ready P c x (area c) (Reduced b v ρ) := by
  intro w
  by_cases he : w = 0
  case neg =>
    refine ⟨x.thread,(Segment.refl P (warpOf c w) x).inputs (fun _ k => k.elim),?_⟩
    intro t ht
    have hw := ht.2
    have hi : ¬t.2.val < 32 := by omega
    obtain ⟨z,r,hz⟩ := other t ht.1 hi _ (h _ ht.1)
    exact ⟨z,r,0,hz,fun _ => by omega⟩
  subst w
  have front := interval tree dev c (Reduction.totals v)
  have fetch : ∀ t, warpOf c 0 t → ∃ z, Lane P t (area c) x.mem x.mem (x.thread t) z blank ∧
      Holds (P.env t) z a.pc (a.input (Reduction.totals v) (Refill.bank ρ 0)) := by
    intro t ht
    have hi : t.2.val < 32 := by
      have he : t.2.val / 32 = 0 := ht.2
      omega
    obtain ⟨z,r,hz⟩ := read t ht.1 hi _ (h _ ht.1)
    refine ⟨z,r,of_words ?_ (Refill.fits ha _ _ _ _)⟩
    have eq : (P.env t).lane.val = t.2.val := by
      simp only [Env.lane,dev.geom.tid,Nat.mod_eq_of_lt hi]
    rwa [Refill.reg_words ha,numbering dev.geom ht,eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := x) (R := area c) (W := blank)
    dev.geom (fun _ => area c) (fun _ => blank)
    (fun _ _ _ => id) (fun _ => by simp [blank]) (fun _ _ _ _ _ e => e.elim) fetch
  refine ⟨y.thread,r,?_⟩
  intro t ht
  obtain ⟨s,pre,hs⟩ := hy _ ht
  have hv := hs.words (Refill.fits hb _ _ _ _)
  rw [Refill.reg_words hb,numbering dev.geom ht] at hv
  refine ⟨s,pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim),_,hv,?_⟩
  intro hz
  have lane : (P.env t).lane.val = 0 := by simp [Env.lane,dev.geom.tid,hz]
  rw [lane,Reduction.block]

theorem Ready.inputs {post : CTA n → Thread → Prop} {S : WriteSet}
    (h : Ready P c x R post) (sub : ∀ l, R l → S l) : Ready P c x S post := by
  intro w
  obtain ⟨g,r,p⟩ := h w
  exact ⟨g,r.inputs sub,p⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
