import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedPaths
import SigabaNeoStd.GPU.PTX.Block.Barrier

/-!
# Scheduling the warp leaders before the block barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

abbrev CTA := Block.Threads
abbrev Files (n : ℕ) := CTA n → Thread

structure Device {n : ℕ} (P : Machine (CTA n)) (C : List PInstr) : Prop where
  geom : Geometry P
  code : ∀ t, (P.env t).code = C
  window : ∀ t, (P.env t).window = 0
  table : ∀ t, Table (P.env t) t.1.val

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {w : Fin 8} {rs : SymRegs} {v : ℕ → ℤ}
    {R : WriteSet} {W : CTA n → WriteSet} {N : Mem}

def assigned (W : CTA n → WriteSet) (c : Fin n) (w : Fin 8) (l : Loc) :=
  ∃ t, warpOf c w t ∧ W t l

def issued (W : CTA n → WriteSet) (c : Fin n) (l : Loc) := ∃ t, blockOf c t ∧ W t l

structure Private (R : WriteSet) (W : CTA n → WriteSet) : Prop where
  free : ∀ t l, W t l → ¬ R l
  unique : ∀ t u l, W t l → W u l → t = u
  inputs : ∀ c l, area c l → ¬ R l
  outputs : ∀ c t l, area c l → ¬ W t l

def Begin (P : Machine (CTA n)) (p : Ports) (c : Fin n) (rs : SymRegs)
    (v : ℕ → ℤ) (R : WriteSet) (W : CTA n → WriteSet) (N : Mem) :=
  ∀ t, blockOf c t → ∃ s, Lane P t (fun l => R l ∨ W t l) P.init N
    (P.env t).start s (W t) ∧ Abs s p.input.pc (regs p.early p.input t.2.val (v t.2.val) rs)

theorem Device.localTable (dev : Device P C) {t : CTA n} (h : blockOf c t) :
    Table (P.env t) c := by rw [← show t.1 = c from h];exact dev.table _

theorem share_exact (c : Fin n) (w : Fin 8) (l : Loc) :
    slot c w l ↔ ∃ t, warpOf c w t ∧ share c t.2.val l := by
  constructor
  · intro h
    refine ⟨(c,⟨32*w.val,by omega⟩),⟨rfl,by change 32*w.val/32 = _;omega⟩,?_⟩
    change share c (32*w.val) l
    rwa [share,ite_eq_left (by omega : 32*w.val%32 = 0),show 32*w.val/32 = w.val by omega]
  · rintro ⟨t,ht,h⟩
    unfold share at h
    split at h
    · rwa [← ht.2]
    · exact h.elim

theorem share_free {t u : CTA n} (ht : warpOf c w t) (hu : warpOf c w u) (l : Loc)
    (a : share c t.2.val l) (b : blank l ∨ share c u.2.val l) : t = u := by
  have head (i : ℕ) (h : share c i l) : i%32 = 0 := by
    unfold share at h
    split at h
    · assumption
    · exact h.elim
  have h := head _ a
  have k := head _ (b.resolve_left id)
  refine Prod.ext (ht.1.trans hu.1.symm) (Fin.ext ?_)
  have := ht.2.trans hu.2.symm
  omega

def lanesOf (v : ℕ → ℤ) (w : Fin 8) (k : ℕ) := v (w.val*32+k)

theorem Scatter.warp (h : Scatter C p rs) (dev : Device P C)
    (free : Private R W) (init : Begin P p c rs v R W N)
    (snap : Snapshot c v N) (w : Fin 8) :
    ∃ f : Files n, Block.Spec P (warpOf c w) 1 (fun l => R l ∨ assigned W c w l)
      (fun l => assigned W c w l ∨ slot c w l) (initial P) ⟨f,N⟩ ∧
      ∀ t, warpOf c w t → Abs (f t) p.bar (pins p t.2.val rs) := by
  classical
  have front := (h.tree w).interval dev.geom dev.code c (lanesOf v w)
  have load : ∀ t, warpOf c w t → ∃ a, Lane P t (fun l => R l ∨ W t l) P.init N
      (P.env t).start a (W t) ∧ Holds (P.env t) a p.input.pc
        (p.input.input (lanesOf v w) (bank p.early w rs)) := by
    intro t ht
    obtain ⟨a,r,ha⟩ := init t ht.1
    refine ⟨a,r,of_words ?_ (fits p.early h.source w _ rs _)⟩
    rw [reg_words _ h.source,numbering dev.geom ht]
    have eq : lanesOf v w (P.env t).lane = v t.2.val := by
      unfold lanesOf
      exact congrArg v (by rw [Nat.mul_comm];exact numbering dev.geom ht)
    rwa [eq]
  obtain ⟨y,r,hy⟩ := front.enter (x := initial P) (R := fun l => R l ∨ assigned W c w l)
    (W := assigned W c w) dev.geom (fun t l => R l ∨ W t l) W
    (fun t ht _ g => g.imp id fun a => ⟨t,ht,a⟩) (fun _ => Iff.rfl)
    (fun t u _ _ l a b => free.unique _ _ _ a (b.elim (fun g => g.resolve_left (free.free t l a)) id))
    load
  have write : ∀ t, warpOf c w t → ∃ b, Lane P t blank N N (y.thread t) b
      (share c t.2.val) ∧ Abs b p.bar (pins p t.2.val rs) := by
    intro t ht
    obtain ⟨s,pre,hs⟩ := hy t ht
    have hv := hs.words (fits p.early h.sink w _ rs _)
    rw [reg_words _ h.sink,numbering dev.geom ht] at hv
    have eq : Reduction.warp 5 (lanesOf v w) (P.env t).lane =
        inWarp v (t.2.val/32) (t.2.val%32) := by
      simp only [inWarp,ht.2,Env.lane,dev.geom.tid]
      rfl
    rw [eq] at hv
    obtain ⟨b,wr,hb⟩ := h.write (M := N) (dev.code t) (dev.window t) (dev.localTable ht.1)
      snap t.2.isLt hv
    have link : Lane P t blank N N (y.thread t) s blank :=
      pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim)
    exact ⟨b,link.before wr,hb⟩
  let : Nonempty Thread := ⟨{}⟩
  choose! f store hf using write
  have tail : Block.Spec P (warpOf c w) 1 blank (slot c w) ⟨y.thread,N⟩ ⟨f,N⟩ := by
    refine warpLanes dev.geom (fun _ => blank) (fun t => share c t.2.val) (fun _ _ _ => id)
      (share_exact _ _) (fun _ _ => share_free) store ?_
    intro t ht
    refine .inr ⟨.cta,by decide,?_⟩
    change reached (P.env t) (f t) .cta
    rw [reached,dev.code,(hf _ ht).2.1,h.sync]
  exact ⟨f,(r.seq tail (fun _ a => a.elim) (fun _ _ _ => rfl)).inputs
    (fun _ a => a.resolve_right id),hf⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
