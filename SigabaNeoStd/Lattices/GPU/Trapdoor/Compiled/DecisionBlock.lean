import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPlanes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAbort

/-!
# The last warp exchange and the continuation on thread zero
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

open PtxSym.Block.Warp
open Refill (list liveAt result consume waiting)

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
    {U : WriteSet} {M F : Mem} {s : Thread}

def frameRegs (base w : ℕ) (work : Buffer) (f : Data) :=
  list (regs base w work (count base) (scaled base (f.total base))) 0

def Dispatch (base w : ℕ) (P : Machine Id) (work : Buffer) (f : Data) (U : WriteSet) (M F : Mem) :=
  ∀ s, Abs s 561 (frameRegs base w work f) →
    ∃ z, Lane P threadZero externalByte M F s z U ∧ Abs z 1003 []

def combined (U : WriteSet) (_ : Id) (l : Loc) := area 0 l ∨ U l

/-- Both decision kernels consist of a single block. Its writes are the
shared reduction words and the result from the leader. -/
theorem finishDecision {P : Machine Id} {R : WriteSet} {z : Files (1*1*1)}
    (run : Block.Spec P (blockOf zero) 2 R (combined U threadZero) (initial P) ⟨z,F⟩)
    (halt : ∀ t, blockOf zero t → finished P t (z t)) : Completed P (combined U) F := by
  classical
  have all : blockOf zero = fun _ => True := by
    funext t
    exact propext (iff_true_intro (single _ _))
  rw [all] at run
  let a := combined U threadZero
  let result : State Id := ⟨z,fun l => if a l then F l else P.init l⟩
  have hold (l) (p : a l) : result.mem l = F l := ite_eq_left p
  have same (l) (p : ¬a l) : result.mem l = P.init l := ite_eq_right p
  have spec := run.change (.refl _) (b := result) ⟨fun _ _ => rfl,fun l e => (hold l e).symm⟩
  refine ⟨result,⟨fun t => halt t (single _ _),?_⟩,fun l ⟨_,e⟩ => hold l e,
    fun l ne => same l fun e => ne ⟨threadZero,e⟩⟩
  have full := spec.frame (U := fun _ => True) (fun l _ => same l)
  simp only [or_true] at full
  exact full

theorem Input.finalLane (h : Input base w key draw work coins heap f)
    (hd : 0 ≤ f.total base) (hb : scaled base (f.total base) < 2^352)
    (post : Dispatch base w (machine base w key draw work coins heap) work f U M F)
    (t : Id) {b : ℤ} (eq : t.2.val = 0 → b = Reduction.block (f.parts (last base)))
    (hs : Abs s 233 (liveAt (result (pass base)) b
      (regs base w work (last base) (f.acc base (last base))) t.2.val)) :
    let P := machine base w key draw work coins heap
    ∃ z, Lane P t (leader externalByte t) M F s z (leader U t) ∧ finished P t z := by
  intro P
  have dev := layout base w key draw work coins heap
  have n := count_range base
  obtain ⟨z,path,hz⟩ := h.advance (R := leader externalByte t) (M := M) (N := F)
    (t := t) (j := last base) (by unfold last; omega) eq hs
  rw [show last base + 1 = count base by unfold last; omega,ite_eq_right (by omega),
    h.acc_eq hd hb] at hz
  obtain ⟨p,r,hp⟩ := straight (R := leader externalByte t) (M := M) (N := F)
    hz (dev.code t) (dev.window t) 1 []
    ((526,ne t.2.val)::list (regs base w work (count base) (scaled base (f.total base))) t.2.val)
    rfl (by live)
  rw [ne_eq t.2.isLt] at hp
  by_cases ht : t.2.val = 0
  · have e : t = threadZero := Prod.ext (single _ _) (Fin.ext ht)
    subst t
    obtain ⟨a,k,ha⟩ := fall (R := externalByte) (M := M) (N := F) (p := 526)
      (dest := 1003) hp (dev.code threadZero) rfl rfl
    obtain ⟨q,u,hq⟩ := post _ (ha.tail rfl)
    exact stop (path.before (r.before (k.before u))) hq (dev.code threadZero) rfl
  · rw [ite_eq_right ht] at hp
    obtain ⟨a,k,ha⟩ := taken (R := leader externalByte t) (M := M) (N := F)
      (p := 526) (dest := 1003) (v := 1) hp (dev.code t) rfl rfl (by decide)
    rw [show leader U t = blank from ite_eq_right ht]
    exact stop (path.before (r.before k)) ha (dev.code t) rfl

theorem runBlock (h : Input base w key draw work coins heap f) (ok : f.status = 0)
    (hd : 0 ≤ f.total base) (hb : scaled base (f.total base) < 2^352)
    (post : Dispatch base w (machine base w key draw work coins heap) work f U
      (start base w key draw work coins heap f) F)
    (free : ∀ l, U l → externalByte l)
    (snap : ∀ l, area 0 l → start base w key draw work coins heap f l = F l) :
    Completed (machine base w key draw work coins heap) (combined U) F := by
  let P := machine base w key draw work coins heap
  let M := start base w key draw work coins heap f
  have dev := layout base w key draw work coins heap
  have n := count_range base
  obtain ⟨g,pre,ready⟩ := h.reduce ok (j := last base) (by unfold last; omega)
  have paths : ExitPaths P zero externalByte U g M F := by
    intro q
    obtain ⟨u,r,hu⟩ := consume (σ := pass base) (base := base) (width := w) dev
      (installed (fun _ => f.parts (last base)) P.init 0) ready q
    refine ⟨u,r,?_⟩
    intro t ht
    obtain ⟨s,z,p,hz,eq⟩ := hu t ht
    obtain ⟨b,k,hb⟩ := h.finalLane hd hb post t eq hz
    have link : Lane P t (leader externalByte t) M F (u t) s blank :=
      (p.toSpec rfl rfl (fun _ e => e.elim) (fun _ e => e.elim) :
        Lane P t blank M F (u t) s blank).inputs (fun _ e => e.elim)
    exact ⟨b,link.before k,hb⟩
  obtain ⟨z,after,halt⟩ := paths.complete dev (by
    rintro l a ⟨_,e⟩
    obtain ⟨_,_,rfl⟩ := owns e
    exact free _ a)
  have run := pre.seq after (fun l a b =>
    outside (a.resolve_left b) (fun _ => f.parts (last base)) P.init) (fun l e _ => snap _ e)
  exact finishDecision run halt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
