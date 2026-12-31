import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLoad
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPackRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAbort

/-!
# From the partial sums to the first decision by thread zero

The proposal status may be tested and updated by the same thread. It is
read after the grid's only barrier, when no other thread touches the proposal.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

def externalByte : WriteSet
  | .byte _ (some (_, none)) _ => False
  | _ => True

def zeros (_ : Id) := blank

theorem privateInputs (key work : Buffer) :
    Private (n := 1*1*1) (reads key work) zeros := by
  refine ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, ?_, fun _ _ _ _ h => h.elim⟩
  rintro c l a ((e|e)|⟨_,_,e⟩)
  · obtain ⟨w,t⟩ := a
    obtain ⟨_,_,rfl⟩ := owns t
    exact e
  all_goals
    obtain ⟨_,_,rfl⟩ := e
    exact no_heap a rfl

abbrev zero : Group := ⟨0,by decide⟩
abbrev threadZero : Id := (zero,⟨0,by decide⟩)
def Data.total (f : Data) := Reduction.block (f.terms 0)
def frameRegs (key draw : Buffer) (f : Data) :=
  packed f.total 1572864 1572896 (u key.addr + 43159624) (u draw.addr + 1880064)

def Dispatch (P : Machine Id) (key draw : Buffer) (f : Data) (U : WriteSet) (N F : Mem) :=
  ∀ s, Abs s 292 (frameRegs key draw f) →
    ∃ z, Lane P threadZero externalByte N F s z U ∧ Abs z 700 []

variable {U : WriteSet} {N F : Mem}

theorem endBlock (hd : 0 ≤ f.total) (hb : f.total < 2^127)
    (post : Dispatch (machine key draw work coins heap) key draw f U N F) :
    Return (n := 1*1*1) (machine key draw work coins heap) ports zero
      (pointers key draw) (f.terms 0) externalByte U N F := by
  intro t _ s z hs hz
  have dev := layout key draw work coins heap
  by_cases ht : t.2.val = 0
  · have eq : t = threadZero := Prod.ext (single _ _) (Fin.ext ht)
    subst t
    rw [hz rfl] at hs
    obtain ⟨a,r,ha⟩ := packLeader (M := N) (N := F) (R := externalByte)
      (dev.code threadZero) (dev.window threadZero) hd hb hs
    obtain ⟨b,k,hb⟩ := post a ha
    exact stop (r.before k) hb (dev.code threadZero) rfl
  · obtain ⟨a,r,ha⟩ := packOther (M := N) (N := F) (R := blank)
      (dev.code t) (dev.window t) ht t.2.isLt hs
    simp only [leader,ite_eq_right ht]
    exact stop r ha (dev.code t) rfl

def combined (U : WriteSet) (_ : Id) (l : Loc) := area 0 l ∨ U l

theorem outside {l : Loc} (e : externalByte l) (v : Terms) (m : Mem) :
    m l = install v m l := by
  cases l with
  | byte _ idx _ =>
    rcases idx with _|⟨_,_|_⟩
    · rfl
    · exact e.elim
    · rfl
  | _ => rfl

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

theorem runBlock (h : Input key draw work coins heap f) (ok : f.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^127)
    (post : Dispatch (machine key draw work coins heap) key draw f U
      (install f.terms (machine key draw work coins heap).init) F)
    (free : ∀ l, U l → externalByte l)
    (snap : ∀ l, area 0 l → install f.terms (machine key draw work coins heap).init l = F l) :
    Completed (machine key draw work coins heap) (combined U) F := by
  classical
  let P := machine key draw work coins heap
  have dev := layout key draw work coins heap
  have cells := installed f.terms P.init 0
  obtain ⟨y,pre,ready⟩ := (scatter _ _ _ _).publish dev (privateInputs key work)
    (beginBlock h ok zero _) cells
  obtain ⟨z,after,halt⟩ := (gather _ _ _ _).complete dev cells ready (endBlock hd hb post)
    (by
      rintro l a ⟨_,t⟩
      obtain ⟨_,_,rfl⟩ := owns t
      exact free _ a)
  have run := pre.seq after (fun l a b =>
    outside (a.resolve_left fun e => b (.inr e)) f.terms P.init)
    (by rintro l (⟨_,_,e⟩|e) _; exact e.elim; exact snap _ e)
  have empty : issued zeros zero = blank :=
    funext fun _ => propext ⟨fun ⟨_,_,e⟩ => e,fun h => h.elim⟩
  simp only [empty,blank,false_or] at run
  exact finishDecision run halt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
