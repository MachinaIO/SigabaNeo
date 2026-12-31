import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSchedule

/-!
# From one thread's control path to an in-place pass
The output memory agrees with the shared tile after the two layers.
No assumption on the order of the threads appears in this construction.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 480000

open Transform
noncomputable section

variable {p n s pc q : ℕ} [Fact p.Prime] {c : Fin n}
  {P : Machine (Block.Threads n)} {tab : Table p} {f : Bool} {a : ℕ → ZMod p}
  {x : State (Block.Threads n)} {ρ σ : Regs n}

def Body {T : Type} (P : Machine T) (t : T) (tab : Table p) (f : Bool)
    (c s g pc q : ℕ) (ρ σ : SymRegs) : Prop :=
  ∀ {x : ℕ → ZMod p} {M N : Mem} {u : Thread},
    Resident tab f c x M → Resident tab f c (tab.pass f s x) N →
    Abs u pc ρ → ∃ z, Lane P t (reads c s g) M N u z (written (cells c s g)) ∧ Abs z q σ

def Transition (P : Machine (Block.Threads n)) (tab : Table p) (f : Bool) (c : Fin n)
    (s pc q : ℕ) (ρ σ : Regs n) : Prop :=
  ∀ (t : Block.Threads n), blockOf c t →
    Body P t tab f c s t.2.val pc q (ρ t) (σ t)

theorem Transition.all (step : Transition P tab f c s pc q ρ σ)
    (r : Staged tab f c a pc ρ x) :
    ∃ y, Step P c s x y ∧ Staged tab f c (tab.pass f s a) q σ y := by
  classical
  let m := image tab f c (tab.pass f s a) x.mem
  have post : Resident tab f c (tab.pass f s a) m := resident _ _ _ _ _
  have one (t : Block.Threads n) (h : blockOf c t) := step t h r.1 post (r.2 t h)
  choose v run ok using one
  let y : State (Block.Threads n) := ⟨fun t => if h : blockOf c t then v t h else x.thread t,m⟩
  have hy (t) (h : blockOf c t) : y.thread t = v t h := dite_eq_left h
  refine ⟨y,fun t h => ?_,post,fun t h => ?_⟩
  · rw [hy t h]
    exact run t h
  · rw [hy t h]
    exact ok t h

/-- Instructions that only change registers can follow a group of
in-place stores, including the jump to the next barrier. -/
theorem leaving {T : Type} {P : Machine T} {t : T} {R W : WriteSet}
    {M N : Mem} {x y z : Thread} (a : Lane P t R M N x y W) (b : Lane P t blank M N y z blank) :
    Lane P t R M N x z W := by
  simpa only [blank,or_false] using a.follow b (fun _ h => h.elim) (fun _ _ h => h.elim)

theorem Body.control {T : Type} {P : Machine T} {t : T} {c g first last : ℕ}
    {before after r₁ r₂ : SymRegs}
    (step : Body P t tab f c s g pc q r₁ r₂)
    (enter : ∀ {M N : Mem} {a : Thread}, Abs a first before →
      ∃ z, Lane P t (reads c s g) M N a z blank ∧ Abs z pc r₁)
    (leave : ∀ {M N : Mem} {a : Thread}, Abs a q r₂ →
      ∃ z, Lane P t blank M N a z blank ∧ Abs z last after) :
    Body P t tab f c s g first last before after := by
  intro x M N a m n h
  obtain ⟨b,l,hb⟩ := enter (M := M) (N := N) h
  obtain ⟨d,w,hd⟩ := step m n hb
  obtain ⟨z,r,hz⟩ := leave (M := M) (N := N) hd
  exact ⟨z,l.before (leaving w r),hz⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
