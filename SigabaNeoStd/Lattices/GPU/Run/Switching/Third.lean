import SigabaNeoStd.Lattices.GPU.Run.Switching.Gather
import SigabaNeoStd.Lattices.GPU.Run.Switching.Dispatch

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


/-! Phase 3 makes a different choice of destination limb for each
tile, then writes the first six forward stages to the output buffer.
A diagonal tile makes no accesses to the coefficient scratch. -/

open Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def thirdRoute (p : Param m) (c : Fin p.grid) :=
  if p.skip c then Route.idle else Route.through .column (selected p c)

def thirdStop : Mode → ℕ
  | .up _ => 3123 | .down _ => 3158

def thirdEnd : Mode → ℕ
  | .up _ => 3164 | .down _ => 3201

theorem inactive3 (D : Device p P x L) {y : State (GridId p)}
    (init : At c y (launchPC m) (post2 p L)) (hc : p.skip c) :
    Result P c .idle 6 (p.outerView x) (thirdEnd m) (pre3 p L) y := by
  cases m with
  | down => exact False.elim hc
  | up e =>
    refine Result.idle D rfl init ?_
    intro t s ht hs
    obtain ⟨a,g,h⟩ := splitGrid (R := ro 1) (M := y.mem) (N := y.mem) D hs
    have flag : look (choice p L t) 1778 = some 1 := by
      rw [choice,show bit (p.skip t.1) = 1 from ite_eq_left (by
        rw [show t.1 = c from ht];exact hc)]
      rfl
    obtain ⟨z,k,hz⟩ := taken (R := ro 1) (M := y.mem) (N := y.mem) (dest := 3164)
      h (D.codeEq t) rfl flag (by decide)
    have sub : Live (choice p L t) (pre3 p L t) := by live
    exact ⟨z,g.before k,hz.sub sub.sub⟩

theorem readThird (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (hc : ¬p.skip c)
    (h : Contains .column 3 (p.readBlock c) (p.coeffView x) y.mem) :
    Starts P c .column (selected p c) (p.twisted x c)
      (launchPC m) (before m 8) (post2 p L) (transformRegs p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  obtain ⟨a,g,ha⟩ := Lift.enter (R := readSet p t) (M := y.mem)
    (N := install "smem" .column t.1 (p.twisted x t.1) y.mem) D hs hc
  obtain ⟨z,f,hz⟩ := gather (t := t) D mem h (installed "smem" _ _ _ _) ha
  exact ⟨z,g.before f,hz⟩

theorem saveThird (D : Device p P x L) (M : Mem) (t : GridId p) (r : Fin 8) :
    let i := pid t.2 r
    Store (P.env t) (record M 6 (p.outerView x)) .generic 8
      (u (L.outAddrs 0) + shl64 (wide (u (t.1.val/4)) 8192 + u (Tile.column.pos t.1 i)) 3).toNat
      (p.outerFwd x t.1 i).toNat (globalCell .column 6 t.1 i) := by
  dsimp only
  rw [Column.output_eq L t r]
  have hi := pid8_lt t.2 r.isLt
  have h := D.storeOut t (p.out_lt t.1 .column hi) (recorded M 6 _ (p.outerView x))
  rw [Param.outerView,Tile.owner_word _ _ hi,Tile.index_word _ _ hi] at h
  exact h

theorem writeThird (D : Device p P x L) :
    Finishes P c .column 6 (p.outerFwd x c) (p.outerView x) (thirdStop m)
      (thirdEnd m) (transformRegs p L) (pre3 p L) := by
  intro t s M ht _ data hs
  change t.1 = c at ht
  subst c
  have rd := colShared (t := t) D data
  have wr := saveThird D M t
  cases m with
  | up e =>
    refine block hs (D.codeEq t) (D.window t) 41 (each t.2 (p.outerFwd x t.1))
      (eight (globalCell .column 6 t.1) t.2) (pre3 p L t) rfl (freeStrip 6 rfl t .column) ?_
    ptx_trace pair8 rd wr (expect (pre3 p L t))
  | down add =>
    refine block hs (D.codeEq t) (D.window t) 43 (each t.2 (p.outerFwd x t.1))
      (eight (globalCell .column 6 t.1) t.2) (pre3 p L t) rfl (freeStrip 6 rfl t .column) ?_
    ptx_trace pair8 rd wr <| And.intro (congrArg some (Coop.follower_eq t))
      (expect (pairRegs p L t))

theorem third (D : Device p P x L) {y : State (GridId p)}
    (stable : Stable P y.mem) (init : At c y (launchPC m) (post2 p L))
    (data : ¬p.skip c → Contains .column 3 (p.readBlock c) (p.coeffView x) y.mem) :
    Result P c (thirdRoute p c) 6 (p.outerView x) (thirdEnd m) (pre3 p L) y := by
  unfold thirdRoute
  split
  · exact inactive3 D init (by assumption)
  · rename_i hc
    have chain : Chain p P x L .column false (Tile.order .column false)
        (before m 8+1) (thirdStop m) (transformRegs p L) (transformRegs p L) := by
      cases m
      · exact Up.difColumn
      · exact Down.difColumn
    exact Result.through (start := before m 8) (inv := false) D rfl (by simp [active])
      (fun _ h => strip.heap h _) (by cases m <;> rfl) (by cases m <;> rfl) init stable
      (readThird D stable hc (data hc)) chain (writeThird D)

end SigabaNeo.Lattices.GPU.Switching
