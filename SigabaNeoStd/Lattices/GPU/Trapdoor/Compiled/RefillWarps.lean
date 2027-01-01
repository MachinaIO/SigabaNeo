import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillRead

/-!
# Entering the first shuffle and leaving the final shuffle of a plane
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

open PtxSym.Block.Warp

variable {σ : Pass} {base width : ℕ} {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {w : Fin 8}
  {f : Files n} {M N : Mem} {R : WriteSet} {a : UInt64} {j x : ℕ} {v : ℕ → ℤ}

/-- The local runs before the first exchange may include the previous
plane's register arithmetic. They read a partial but never write. -/
def Source (σ : Pass) (P : Machine (CTA n)) (c : Fin n) (R : WriteSet) (f : Files n)
    (M : Mem) (a : UInt64) (j x : ℕ) (v : ℕ → ℤ) :=
  ∀ w : Fin 8, ∃ g : Files n, Block.Spec P (warpOf c w) 1 R blank ⟨f,M⟩ ⟨g,M⟩ ∧
    ∀ t, warpOf c w t → ∃ b, Lane P t R M M (g t) b blank ∧
      Abs b (σ.pc 52) (liveAt (partials σ) (v t.2.val) (σ.frame a j x) t.2.val)

def waitingWords (σ : Pass) (a : UInt64) (j x : ℕ) (v : ℕ → ℤ) (i : ℕ) :=
  liveAt (subtotal σ) (inWarp v (i/32) (i%32)) (σ.frame a j x) i

theorem Source.reduce (h : Source σ P c R f M a j x v)
    (dev : Device P (σ.kernel base width).body) (hj : j < 11) (w : Fin 8) :
    ∃ y : Files n, Block.Spec P (warpOf c w) 1 R blank ⟨f,M⟩ ⟨y,M⟩ ∧
      ∀ t, warpOf c w t → ∃ b, Lane P t blank M M (y t) b blank ∧
        Abs b (beforeStore σ j) (waitingWords σ a j x v t.2.val) := by
  obtain ⟨g,p,ready⟩ := h w
  have front : Interval P c w
      (σ.pc 52) ((partials σ).input (lanesOf v w) (bank (σ.frame a j x) w)) (σ.pc 154)
      ((subtotal σ).input (Reduction.warp 5 (lanesOf v w)) (bank (σ.frame a j x) w)) :=
    (first σ base width a j x w).pause (full_warp dev.geom c w) (fun t _ => dev.code t) _
  have fetch : ∀ t, warpOf c w t → ∃ b, Lane P t R M M (g t) b blank ∧
      Holds (P.env t) b (σ.pc 52) ((partials σ).input (lanesOf v w) (bank (σ.frame a j x) w)) := by
    intro t ht
    obtain ⟨b,r,hb⟩ := ready t ht
    refine ⟨b,r,of_words ?_ (fits (a := partials σ) rfl _ _ _ _)⟩
    rw [reg_words (a := partials σ) rfl,numbering dev.geom ht]
    have eq : lanesOf v w (P.env t).lane = v t.2.val := by
      unfold lanesOf
      exact congrArg v (by rw [Nat.mul_comm];exact numbering dev.geom ht)
    rwa [eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := ⟨g,M⟩) (R := R) (W := blank)
    dev.geom (fun _ => R) (fun _ => blank)
    (fun _ _ _ => id) (fun _ => by simp [blank]) (fun _ _ _ _ _ e => e.elim) fetch
  refine ⟨y.thread,p.overwrite r (fun _ _ _ => rfl),?_⟩
  intro t ht
  obtain ⟨s,pre,hs⟩ := hy t ht
  have hv := hs.words (fits (a := subtotal σ) rfl _ _ _ _)
  rw [reg_words (a := subtotal σ) rfl,numbering dev.geom ht] at hv
  have eq : Reduction.warp 5 (lanesOf v w) (P.env t).lane =
      inWarp v (t.2.val/32) (t.2.val%32) := by
    simp only [inWarp,ht.2,Env.lane,dev.geom.tid]
    rfl
  rw [eq] at hv
  obtain ⟨b,go,hb⟩ := Refill.guard (R := blank) (M := M) (N := M)
    (dev.code t) (dev.window t) hj hv
  have link : Lane P t blank M M (y.thread t) s blank :=
    pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim)
  exact ⟨b,link.before go,hb⟩

/-- Only the first warp computes a second sum. Only its lane zero uses it. -/
def Remaining (σ : Pass) (P : Machine (CTA n)) (c : Fin n) (w : Fin 8) (f : Files n)
    (M : Mem) (a : UInt64) (j x : ℕ) (v : ℕ → ℤ) :=
  ∀ t, warpOf c w t → ∃ b z, Lane P t blank M M (f t) b blank ∧
    Abs b (σ.pc 232) (liveAt (result σ) z (σ.frame a j x) t.2.val) ∧
      (t.2.val = 0 → z = Reduction.block v)

theorem consume (dev : Device P (σ.kernel base width).body)
    (snap : Snapshot c v M)
    (hs : ∀ t, blockOf c t → Abs (f t) (σ.pc 162) (waiting σ a j x t.2.val)) (w : Fin 8) :
    ∃ y : Files n, Block.Spec P (warpOf c w) 1 (area c) blank ⟨f,M⟩ ⟨y,M⟩ ∧
      Remaining σ P c w y M a j x v := by
  by_cases he : w = 0
  case neg =>
    refine ⟨f,(Segment.refl P (warpOf c w) ⟨f,M⟩).inputs (fun _ k => k.elim),?_⟩
    intro t ht
    have hw := ht.2
    have hi : ¬t.2.val < 32 := by omega
    obtain ⟨z,b,hz⟩ := selectWarp (R := blank) (M := M) (N := M) (dev.code t)
      (dev.window t) t.2.isLt (hs _ ht.1)
    rw [ite_eq_right hi] at hz
    exact ⟨z,0,b,hz,fun _ => by omega⟩
  subst w
  have front : Interval P c 0
      (σ.pc 170) ((totals σ).input (Reduction.totals v) (bank (σ.frame a j x) 0)) (σ.pc 232)
      ((result σ).input (Reduction.warp 3 (Reduction.totals v)) (bank (σ.frame a j x) 0)) :=
    (second σ base width a j x).pause (full_warp dev.geom c 0) (fun t _ => dev.code t) _
  have fetch : ∀ t, warpOf c 0 t → ∃ b, Lane P t (area c) M M (f t) b blank ∧
      Holds (P.env t) b (σ.pc 170)
        ((totals σ).input (Reduction.totals v) (bank (σ.frame a j x) 0)) := by
    intro t ht
    have hi : t.2.val < 32 := by
      have he : t.2.val / 32 = 0 := ht.2
      omega
    obtain ⟨b,r,hb⟩ := read (N := M) (dev.code t) (dev.window t) (dev.localTable ht.1)
      snap hi (hs _ ht.1)
    refine ⟨b,r,of_words ?_ (fits (a := totals σ) rfl _ _ _ _)⟩
    have eq : (P.env t).lane.val = t.2.val := by
      simp only [Env.lane,dev.geom.tid,Nat.mod_eq_of_lt hi]
    rwa [reg_words (a := totals σ) rfl,numbering dev.geom ht,eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := ⟨f,M⟩) (R := area c) (W := blank)
    dev.geom (fun _ => area c) (fun _ => blank)
    (fun _ _ _ => id) (fun _ => by simp [blank]) (fun _ _ _ _ _ e => e.elim) fetch
  refine ⟨y.thread,r,?_⟩
  intro t ht
  obtain ⟨s,pre,hb⟩ := hy _ ht
  have hv := hb.words (fits (a := result σ) rfl _ _ _ _)
  rw [reg_words (a := result σ) rfl,numbering dev.geom ht] at hv
  refine ⟨s,_,pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim),hv,?_⟩
  intro hz
  have lane : (P.env t).lane.val = 0 := by simp [Env.lane,dev.geom.tid,hz]
  rw [lane,Reduction.block]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
