import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionBlock
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillPlanes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSaveResult
import SigabaNeoStd.GPU.PTX.Block.ChoiceContinuation
import SigabaNeoStd.GPU.PTX.Block.ChoiceWarps

/-!
# Finishing the refinement block after the last exchange

The compiled leader calls a routine that clobbers its carry, so the block
ends in a schedule-dependent local state with fixed memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte combined)
variable {U : WriteSet} {F : Mem}

/-- The leader runs the status check and any remaining comparisons. A call
may clobber the carry, so the final registers depend on the path taken. -/
def Dispatch (σ : Shape) (P : Machine Id) (work : Buffer) (f : Data) (U : WriteSet) (M F : Mem) :=
  ∀ s, Abs s (σ.pc 525) (list (frame (u work.addr) 11 (f.acc 11)) 0) →
    Choice.Single P headLane externalByte M F s (finished P headLane) U

theorem Shape.Input.finalLane (h : σ.Input base w key draw work k heap f a)
    (post : Dispatch σ (σ.machine base w key draw work k heap) work f U M F) (t : Id)
    {b : ℤ} (hb : t.2.val = 0 → b = Reduction.block (f.parts 10))
    (hs : Abs s (σ.pc 232) (liveAt (result (.refill σ)) b (frame (u work.addr) 10 (f.acc 10)) t.2.val)) :
    let P := σ.machine base w key draw work k heap
    Choice.Single P t (Sum.leader externalByte t) M F s (finished P t) (Sum.leader U t) := by
  shapes σ <;>
  · intro P
    have dev := σ.layout base w key draw work k heap
    by_cases ht : t.2.val = 0
    · have eq : t = headLane := Prod.ext (Fin.ext (by change t.1.val = 0; have := t.1.isLt; omega))
        (Fin.ext ht)
      subst t
      obtain ⟨z,path,hz⟩ := h.advance (R := externalByte) (M := M) (N := M)
        (t := headLane) (j := 10) (by decide) hb hs
      change Abs z (σ.pc 524) (list (frame (u work.addr) 11 (f.acc 11)) 0) at hz
      obtain ⟨b,r,ha⟩ := fall (R := externalByte) (M := M) (N := M)
        (p := 10) (dest := σ.pc 4110) hz (dev.code headLane) rfl rfl
      exact Choice.Single.before (path.before r) (post b ha)
    · obtain ⟨z,path,hz⟩ := h.advance (R := Sum.leader externalByte t) (M := M) (N := F)
        (t := t) (j := 10) (by decide) hb hs
      change Abs z (σ.pc 524) (list (frame (u work.addr) 11 (f.acc 11)) t.2.val) at hz
      have test : look (list (frame (u work.addr) 11 (f.acc 11)) t.2.val) 10 = some 1 := by
        change some (if t.2.val = 0 then (0:UInt64) else 1) = _
        rw [ite_eq_right ht]
      obtain ⟨b,r,ha⟩ := taken (R := Sum.leader externalByte t) (M := M) (N := F)
        (p := 10) (dest := σ.pc 4110) (v := 1) hz (dev.code t) rfl test (by decide)
      rw [show Sum.leader U t = blank from ite_eq_right ht]
      obtain ⟨w,q,done⟩ := stop (path.before r) ha (dev.code t) (Save.exit_code σ base w)
      exact Choice.Single.plain q done

/-- The last exchange of a warp, followed by the independent lanes. -/
theorem Shape.Input.retire (h : σ.Input base w key draw work k heap f a) {g : Files (1*1*1)}
    (post : Dispatch σ (σ.machine base w key draw work k heap) work f U M F)
    (snap : Snapshot 0 (f.parts 10) M)
    (hs : ∀ t, blockOf zero t →
      Abs (g t) (σ.pc 162) (waiting (.refill σ) (u work.addr) 10 (f.acc 10) t.2.val))
    (q : Fin 8) :
    let P := σ.machine base w key draw work k heap
    Choice.Run P (warpOf zero q) 1 (fun l => area 0 l ∨ assigned (Sum.leader externalByte) zero q l)
      (assigned (Sum.leader U) zero q) ⟨g,M⟩ F (finished P) := by
  intro P
  have dev := σ.layout base w key draw work k heap
  obtain ⟨u,r,hu⟩ := consume (σ := .refill σ) dev snap hs q
  have tail : Choice.Run P (warpOf zero q) 1 (assigned (Sum.leader externalByte) zero q)
      (assigned (Sum.leader U) zero q) ⟨u,M⟩ F (finished P) := by
    refine Choice.Run.warpLanes dev.geom (Sum.leader externalByte) (Sum.leader U)
      (fun t ht _ a => ⟨t,ht,a⟩) (fun _ => Iff.rfl) ?_ ?_ (fun _ _ _ halt => .inl halt.1)
    · intro t a ht ha l e b
      have first := (only_leader e).1
      have second := b.elim (fun k => (only_leader k).1) (fun k => (only_leader k).1)
      exact Prod.ext (ht.1.trans ha.1.symm) (Fin.ext (first.trans second.symm))
    · intro t ht
      obtain ⟨s,b,pre,hb,eq⟩ := hu t ht
      have link : Lane P t (Sum.leader externalByte t) M M (u t) s blank :=
        (pre.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim) :
          Lane P t blank M M (u t) s blank).inputs (fun _ e => e.elim)
      exact (Choice.Single.before link (h.finalLane post t eq hb)).group rfl (fun _ _ => rfl)
  have all := Choice.Run.before
    (R := fun l => area 0 l ∨ assigned (Sum.leader externalByte) zero q l)
    (r.inputs fun _ => Or.inl) (tail.inputs fun _ => Or.inr)
    (fun _ _ _ => rfl) (fun _ e => e.elim)
  simp only [blank,false_or] at all
  exact all

theorem Shape.Input.finish (h : σ.Input base w key draw work k heap f a) {g : Files (1*1*1)}
    (post : Dispatch σ (σ.machine base w key draw work k heap) work f U M F)
    (snap : Snapshot 0 (f.parts 10) M)
    (hs : ∀ t, blockOf zero t →
      Abs (g t) (σ.pc 162) (waiting (.refill σ) (u work.addr) 10 (f.acc 10) t.2.val))
    (diff : ∀ l, U l → ¬area 0 l) :
    let P := σ.machine base w key draw work k heap
    Choice.Run P (blockOf zero) 2 (fun l => area 0 l ∨ externalByte l) U ⟨g,M⟩ F (finished P) := by
  intro P
  have dev := σ.layout base w key draw work k heap
  refine Choice.Run.blockWarps dev.geom
    (fun i l => area 0 l ∨ assigned (Sum.leader externalByte) zero i l)
    (assigned (Sum.leader U) zero) (fun i l a => a.imp id fun ⟨_,_,k⟩ => (only_leader k).2)
    ?_ ?_ (h.retire post snap hs) (fun _ _ _ halt => .inl halt.1)
  · intro l
    refine ⟨fun a => ⟨⟨0,by decide⟩,(zero,⟨0,by decide⟩),⟨rfl,by change (0:ℕ)/32 = 0;decide⟩,?_⟩,
      fun ⟨_,_,_,k⟩ => (only_leader k).2⟩
    simpa [Sum.leader] using a
  · rintro i j l ⟨t,ht,a⟩ ((b|⟨u,hu,b⟩)|⟨u,hu,b⟩)
    · exact (diff l (only_leader a).2 b).elim
    all_goals
      have k := (only_leader a).1.trans (only_leader b).1.symm
      exact Fin.ext (ht.2.symm.trans ((congrArg (· / 32) k).trans hu.2))

def start (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (f : Data) :=
  scratch f 10 (σ.machine base w key draw work k heap).init

theorem Shape.Input.run (h : σ.Input base w key draw work k heap f a)
    (post : Dispatch σ (σ.machine base w key draw work k heap) work f U
        (start σ base w key draw work k heap f) F)
    (free : ∀ l, U l → externalByte l)
    (snap : ∀ l, area 0 l → start σ base w key draw work k heap f l = F l) :
    Maximum.Executes (σ.machine base w key draw work k heap) (combined U DecisionFirst.threadZero)
      (fun y => ∀ l, combined U DecisionFirst.threadZero l → y.mem l = F l) := by
  let P := σ.machine base w key draw work k heap
  obtain ⟨g,r,hg⟩ := h.reduce (j := 10) (by decide)
  have tail := h.finish post (installed (fun _ => f.parts 10) P.init 0) hg (by
    rintro l a ⟨_,e⟩
    obtain ⟨_,_,rfl⟩ := owns e
    exact free _ a)
  let whole : Id → Prop := blockOf zero
  have all : Choice.Run P whole 2 (fun l => area 0 l ∨ externalByte l)
      (fun l => area 0 l ∨ U l) (initial P) F (finished P) := Choice.Run.before
    (r.inputs fun l e => e.elim (fun s => Or.inr (stable_ext _ s)) Or.inl) tail
    (fun _ a b => DecisionFirst.outside (a.resolve_left b) (fun _ => f.parts 10) P.init)
    (fun l e _ => snap l e)
  have full : whole = fun _ => True :=
    funext fun t => propext (iff_true_intro (DecisionFirst.single _ _))
  rw [full] at all
  exact all.finish fun _ _ => id

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
