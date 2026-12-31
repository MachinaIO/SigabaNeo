import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Blocks

/-!
# Entering a block reduction after a previous warp exchange

The live registers may differ by lane. An earlier exchange can leave
local work pending, such as a store by the block leader. The next tree
consumes that work before touching the shared array again.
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

/-- Lane-local paths pending after the last full-warp synchronization. -/
def Ready (P : Machine (CTA n)) (c : Fin n) (x : State (CTA n)) (R : WriteSet)
    (post : CTA n → Thread → Prop) :=
  ∀ w : Fin 8, ∃ f : Files n, Block.Spec P (warpOf c w) 1 R blank x ⟨f,x.mem⟩ ∧
    ∀ t, warpOf c w t → ∃ z, Lane P t blank x.mem x.mem (f t) z blank ∧ post t z

theorem ready (h : At c x pc (fun t => σ t.2.val)) :
    Ready P c x R (fun t z => Abs z pc (σ t.2.val)) :=
  fun w => ⟨_,(Segment.refl P (warpOf c w) x).inputs (fun _ k => k.elim),
    fun t ht => ⟨_,Lane.nil _,h t ht.1⟩⟩

/-- The first warp tree has run. It has written only lane-private global words. -/
def Pending (P : Machine (CTA n)) (c : Fin n) (x : State (CTA n))
    (R : WriteSet) (W : CTA n → WriteSet) (N : Mem) (pc : ℕ) (σ : ℕ → SymRegs) :=
  ∀ w : Fin 8, ∃ f : Files n,
    Block.Spec P (warpOf c w) 1 R (assigned W c w) x ⟨f,N⟩ ∧
    ∀ t, warpOf c w t → ∃ z, Lane P t blank N N (f t) z blank ∧ Abs z pc (σ t.2.val)

def totals (b : Stage) (v : ℕ → ℤ) (ρ : Saved) (i : ℕ) :=
  liveAt b (inWarp v (i/32) (i%32)) ρ i

theorem interval {w : Fin 8} {m : ℕ}
    (h : Path C (Refill.bank ρ w) a b m) (dev : Device P C) (c : Fin n) (v : ℕ → ℤ) :
    Interval P c w a.pc (a.input v (Refill.bank ρ w)) b.pc
      (b.input (Reduction.warp m v) (Refill.bank ρ w)) := by
  obtain ⟨ss,rfl,tree⟩ := h
  exact tree.pause (full_warp dev.geom c w) (fun t _ => dev.code t) v

structure Independent (R : WriteSet) (W : CTA n → WriteSet) : Prop where
  free : ∀ t l, W t l → ¬ R l
  unique : ∀ t u l, W t l → W u l → t = u

theorem Ready.reduce {post : CTA n → Thread → Prop}
    (h : Ready P c x R post) (dev : Device P C) (free : Independent R W)
    (ha : a.saved = []) (hb : b.saved = []) (tree : ∀ w, Path C (Refill.bank ρ w) a b 5)
    (enter : ∀ t, blockOf c t → ∀ s, post t s →
      ∃ z, Lane P t R x.mem N s z (W t) ∧
        Abs z a.pc (liveAt a (v t.2.val) ρ t.2.val)) :
    Pending P c x R W N b.pc (totals b v ρ) := by
  intro w
  obtain ⟨g,pre,step⟩ := h w
  have front := interval (tree w) dev c (lanesOf v w)
  have load : ∀ t, warpOf c w t → ∃ z, Lane P t R x.mem N
      (g t) z (W t) ∧ Holds (P.env t) z a.pc
        (a.input (lanesOf v w) (Refill.bank ρ w)) := by
    intro t ht
    obtain ⟨s,r,hs⟩ := step t ht
    obtain ⟨z,q,hz⟩ := enter t ht.1 s hs
    have link : Lane P t R x.mem N (g t) s blank :=
      Block.Spec.inputs (r.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim))
        (fun _ e => e.elim)
    refine ⟨z,link.before q,of_words ?_ (Refill.fits ha _ _ _ _)⟩
    rw [Refill.reg_words ha,numbering dev.geom ht]
    have eq : lanesOf v w (P.env t).lane = v t.2.val := by
      unfold lanesOf
      exact congrArg v (by rw [Nat.mul_comm];exact numbering dev.geom ht)
    rwa [eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := ⟨g,x.mem⟩) (R := R)
    (W := assigned W c w) dev.geom (fun _ => R) W
    (fun _ _ _ => id) (fun _ => Iff.rfl)
    (fun t u _ _ l d e => free.unique _ _ _ d (e.resolve_left (free.free t l d)))
    load
  refine ⟨y.thread,?_,?_⟩
  · have both := (pre.seq r (fun _ _ _ => rfl) (fun _ e => e.elim)).inputs
      (S := R) (fun _ e => e.elim id id)
    simpa only [blank,false_or] using both
  intro t ht
  obtain ⟨s,p,hs⟩ := hy _ ht
  have hv := hs.words (Refill.fits hb _ _ _ _)
  rw [Refill.reg_words hb,numbering dev.geom ht] at hv
  have eq : Reduction.warp 5 (lanesOf v w) (P.env t).lane =
      inWarp v (t.2.val/32) (t.2.val%32) := by
    simp only [inWarp,ht.2,Env.lane,dev.geom.tid]
    rfl
  rw [eq] at hv
  exact ⟨s,p.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim),hv⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Pass
