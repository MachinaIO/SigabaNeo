import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInput

/-!
# An unprepared key reported through the proposal status

A nonzero key status falls through the branch at instruction 12. Thread zero
copies that status into `Proposal::status` at instruction 16. Every thread then
exits at instruction 1003, before any shuffle, barrier or shared access.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open WorkLayout

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

/-- Only thread zero writes, and only the proposal status. -/
def refused (w : ℕ) (draw : Buffer) : Id → WriteSet := leader (draw.field 4 (drawStatus w))

/-- The copied status. Only the bytes of the status field are observable. -/
def report (draw : Buffer) (f : Data) : Mem := draw.image 4 fun _ => f.status

theorem status_free (h : Input base w key draw work coins heap f) (l : Loc)
    (a : draw.field 4 (drawStatus w) l) : ¬head w key l := by
  rintro (e|e)
  · obtain ⟨_,_,rfl⟩ := a
    exact e
  · exact Buffer.apart a (Buffer.disjoint h.apart e)

theorem single (a b : Group) : a = b := Fin.ext (by omega)

theorem leave (h : Input base w key draw work coins heap f) (bad : f.status ≠ 0) (t : Id) :
    Done (machine base w key draw work coins heap) t (head w key) (refused w draw) (report draw f) := by
  let P := machine base w key draw work coins heap
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      (kernel base w) t
  have hl : t.2.val < 256 := t.2.isLt
  obtain ⟨s,r,hs⟩ := boot h t (report draw f)
  rw [checked,show valid f.status = 0 from ite_eq_right bad] at hs
  by_cases h0 : t.2.val = 0
  · have e : refused w draw t = draw.field 4 (drawStatus w) := ite_eq_left h0
    have flag : (if (u t.2.val).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32
        then (0:UInt64) else 1) = 0 := by
      rw [h0]
      rfl
    obtain ⟨b,wr,hb⟩ := Block.block (P := P) (t := t) (R := blank) (M := P.init)
      (N := report draw f) hs hc hw 5 [] [draw.field 4 (drawStatus w)] [] rfl
      (fun _ _ k => k.elim) ⟨rfl,congrArg some flag,putStatus h t f.status h.status.1,trivial⟩
    simp only [written,blank,or_false] at wr
    obtain ⟨d,jump,hd⟩ := branch (P := P) (t := t) (R := blank) (M := P.init)
      (N := report draw f) hb hc (dest := 1003) (g := none) rfl rfl
    have all : Lane P t (head w key) P.init (report draw f) (P.env t).start d (refused w draw t) := by
      rw [e]
      exact r.before (Block.Spec.inputs (wr.after jump (fun _ _ k => k.elim)) (fun _ k => k.elim))
    exact done all hd hc rfl (fun _ k => .inl k)
  · have e : refused w draw t = blank := ite_eq_right h0
    have flag : (if (u t.2.val).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32
        then (0:UInt64) else 1) = 1 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      exact ite_eq_right h0
    obtain ⟨b,test,hb⟩ := straight (P := P) (t := t) (R := head w key) (M := P.init)
      (N := report draw f) hs hc hw 3 [] [(14,1)] rfl ⟨rfl,congrArg some flag,trivial⟩
    obtain ⟨d,jump,hd⟩ := taken (P := P) (t := t) (M := P.init) (N := report draw f)
      (R := head w key) (v := 1) hb hc (dest := 1003) rfl rfl (by decide)
    have all : Lane P t (head w key) P.init (report draw f) (P.env t).start d (refused w draw t) := by
      rw [e]
      exact r.before (test.before jump)
    exact done all hd hc rfl (fun _ k => .inl k)

/-- All 256 threads exit and exactly the status field of the proposal changes. -/
theorem abort (h : Input base w key draw work coins heap f) (bad : f.status ≠ 0) :
    Completed (machine base w key draw work coins heap) (refused w draw) (report draw f) := by
  classical
  let P := machine base w key draw work coins heap
  choose stop go halt using leave h bad
  let U (l : Loc) := ∃ t, refused w draw t l
  let y : State Id := ⟨stop,fun l => if U l then report draw f l else P.init l⟩
  have changed (l : Loc) (a : U l) : y.mem l = report draw f l := ite_eq_left a
  have keep (l : Loc) (a : ¬U l) : y.mem l = P.init l := ite_eq_right a
  have ended : Ended P y := halt
  have block : Block.Spec P (blockOf (n := 1*1*1) 0) 2 (fun l => head w key l ∨ U l) U
      (initial P) y := by
    refine blockLanes (n := 1*1*1) (layout base w key draw work coins heap).geom
      (fun t l => head w key l ∨ refused w draw t l) (refused w draw)
      (fun t _ l a => a.imp id fun k => ⟨t,k⟩)
      (fun l => ⟨fun ⟨t,k⟩ => ⟨t,single _ _,k⟩,fun ⟨t,_,k⟩ => ⟨t,k⟩⟩) ?_ ?_
      (fun t _ => .inl (halt t).1)
    · intro t v _ _ l a b
      change Id at t v
      have first := only_leader a
      have second : v.2.val = 0 := by
        rcases b with (b|b)|b
        · exact (status_free h l first.2 b).elim
        · exact (only_leader b).1
        · exact (only_leader b).1
      exact Prod.ext (single _ _) (Fin.ext (first.1.trans second.symm))
    · intro t _
      exact (go t).change (.refl _) ⟨fun _ _ => rfl,fun l a => (changed l ⟨t,a⟩).symm⟩
  have whole : blockOf (n := 1*1*1) 0 = fun _ => True :=
    funext fun t => propext ⟨fun _ => trivial,fun _ => single _ _⟩
  rw [whole] at block
  refine ⟨y,⟨ended,?_⟩,changed,keep⟩
  simpa only [or_true] using (block.inputs (S := fun _ => True) (fun _ _ => trivial)).frame
    (U := fun _ => True) (fun l _ => keep l)

/-- The host reads back the key status from the proposal. -/
theorem reported (h : Input base w key draw work coins heap f) {z : State Id}
    (out : Output (machine base w key draw work coins heap) (refused w draw) (report draw f) z) :
    draw.initialized z.mem 4 (drawStatus w) f.status :=
  out.read (f := fun _ => f.status) h.status.1
    ⟨((0,0) : Id),fun _ a => a⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
