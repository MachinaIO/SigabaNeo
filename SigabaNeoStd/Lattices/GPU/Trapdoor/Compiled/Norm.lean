import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLeader

/-!
# The compiled Gram row grid for a matrix within the key bound
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

open Maximum

variable {key : Buffer} {heap : List Alloc} {f : Data}

theorem endBlock (h : Input key heap f) (ok : limit f < 17683185666) (c : Group) :
    Update (n := 31*1*1) (machine key heap) ports c (keep key) (terms f c)
      (memory key f) (bound key) (request f) := by
  intro t ht s z hs hz
  change Id at t
  let P := machine key heap
  let m := memory key f
  have dev := layout key heap
  have hc := dev.code t
  have hw := dev.window t
  obtain ⟨a,flag,ha⟩ := straight (P := P) (t := t) (R := blank) (M := m) (N := m)
    hs hc hw 1 [] [(222,ne t.2.val),(152,u (lo z)),(4,u key.addr)] rfl
    ⟨rfl,rfl,rfl,trivial⟩
  rw [ne_eq t.2.isLt] at ha
  change t.1 = c at ht
  subst c
  unfold request
  by_cases e : t.2.val = 0
  · rw [ite_eq_left e]
    have lim : total f t.1 < 17683185666 :=
      lt_of_le_of_lt (Finset.le_sup (f := total f) (Finset.mem_univ t.1)) ok
    have val : lo z = total f t.1 := by
      rw [hz e,total_eq]
      unfold lo
      omega
    rw [ite_eq_left e,val] at ha
    obtain ⟨b,step,hb⟩ := fall (P := P) (t := t) (R := blank) (M := m) (N := m)
      (dest := 212) (p := 222) ha hc rfl rfl
    refine Maximum.Path.before (flag.before step) (atomic h t _ lim ?_)
    exact hb.sub (Live.sub ⟨rfl,rfl,trivial⟩)
  · rw [ite_eq_right e]
    rw [ite_eq_right e] at ha
    obtain ⟨b,step,hb⟩ := taken (P := P) (t := t) (R := blank) (M := m) (N := m)
      (dest := 212) (p := 222) (v := 1) ha hc rfl rfl (by decide)
    obtain ⟨_,go,done⟩ := stop (flag.before step) hb hc rfl
    exact .plain go done

def writes (key : Buffer) (l : Loc) := modified (payload key) l ∨ (bound key).owns l

theorem distinctBound (key : Buffer) (l : Loc) (a : (bound key).owns l) :
    ¬(argsOnly l ∨ modified (payload key) l) := by
  rintro (e | ⟨c,⟨t,_,h⟩|area⟩)
  · obtain ⟨_,_,rfl⟩ := (Buffer.maximum_owns _).mp a
    exact e
  · exact apart h a
  · obtain ⟨_,_,rfl⟩ := (Buffer.maximum_owns _).mp a
    exact no_heap area rfl

theorem execute (h : Input key heap f) (ok : limit f < 17683185666) :
    Maximum.Executes (machine key heap) (writes key)
      (fun y => (bound key).Has y.mem (limit f) ∧
        ∀ l, modified (payload key) l → y.mem l = memory key f l) :=
  Sum.maximum (n := 31*1*1) (v := terms f) (layout key heap) (scatter _) (gather _)
    (privateData key) (distinctBound key) (beginBlock h) (fun _ => installed _ _ _)
    (endBlock h ok) ((Buffer.maximum_has _ _).mpr h.initial) (upper f) (attained f)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
