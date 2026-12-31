import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLeader

/-!
# The compiled Gram row grid for a matrix within the key bound
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

open Maximum

variable {key : Buffer} {heap : List Alloc} {f : Data}

theorem endBlock (h : Input w key heap f) (ok : limit w f < threshold w) (c : Group w) :
    Update (n := w*1*1) (machine w key heap) ports c (keep key) (terms w f c)
      (memory w key f) (bound w key) (request (w := w) f) := by
  intro t ht s z hs hz
  change Id w at t
  let P := machine w key heap
  let m := memory w key f
  have dev := layout (w := w) key heap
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
    have lim : total (w := w) f t.1 < threshold w :=
      lt_of_le_of_lt (Finset.le_sup (f := total (w := w) f) (Finset.mem_univ t.1)) ok
    have val : lo z = total (w := w) f t.1 := by
      rw [hz e,total_eq h.width]
      have := sizes w
      have := h.width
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

def writes (w : ℕ) (key : Buffer) (l : Loc) := modified (payload (w := w) key) l ∨ (bound w key).owns l

theorem distinctBound (key : Buffer) (l : Loc) (a : (bound w key).owns l) :
    ¬(argsOnly l ∨ modified (payload (w := w) key) l) := by
  rintro (e | ⟨c,⟨t,_,h⟩|area⟩)
  · obtain ⟨_,_,rfl⟩ := (Buffer.maximum_owns _).mp a
    exact e
  · exact apart h a
  · obtain ⟨_,_,rfl⟩ := (Buffer.maximum_owns _).mp a
    exact no_heap area rfl

theorem execute (h : Input w key heap f) (ok : limit w f < threshold w) :
    Maximum.Executes (machine w key heap) (writes w key)
      (fun y => (bound w key).Has y.mem (limit w f) ∧
        ∀ l, modified (payload (w := w) key) l → y.mem l = memory w key f l) :=
  Sum.maximum (n := w*1*1) (v := terms w f) (layout (w := w) key heap) (scatter w _) (gather w _)
    (privateData key) (distinctBound key) (beginBlock h) (fun _ => installed _ _ _)
    (endBlock h ok) ((Buffer.maximum_has _ _).mpr h.initial) (upper f) (attained h.positive f)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
