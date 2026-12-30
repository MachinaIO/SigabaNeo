import SigabaNeoStd.Lattices.GPU.Run.Switching.LineIO
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.InverseLine

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

private def startAddr (p : Param (.down add)) (L : Layout (.down add)) (c j : ℕ) :=
  let base := shl64 (wide (u (p.l+1)) (shrw 32 (u c) 2) + u p.l) 13
  u (L.inAddrs (Mode.down add).src) + shl64 ((base ||| partOffset c)+low32 (u j)) 3

theorem readFirst (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (hc : c.val < 4*p.rows) :
    Starts P c .line blank (p.prepare x c) 0 66 (initialRegs p) (localSeed p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  let dst := install "smem" .line t.1 (p.prepare x t.1) y.mem
  obtain ⟨a,g,ha⟩ := enterActive (R := inputs blank) (N := dst)
    D mem (fun _ => Or.inl) hc hs
  have gc := p.grid32 t.1
  have hl := p.l_small
  have sm : p.srcRow t.1 < 2^32 := by
    have lim : p.srcRow t.1 < 2*(p.l+1) := p.src_lt t.1 hc
    have lim' : p.l < 2^30 := p.cols_le
    omega
  have addr : startAddr p L t.1 t.2 = address (u (L.inAddrs (Mode.down add).src))
      (8192*p.srcRow t.1+Tile.line.pos t.1 t.2) := by
    unfold startAddr
    rw [quarter gc,wide_eq (by omega) (by omega),← UInt64.ofNat_add,Nat.mul_comm (p.l+1)]
    change u _ + shl64 ((shl64 (u (p.srcRow t.1)) 13 ||| partOffset t.1) + low32 (u t.2)) 3 = _
    rw [shift8192 (by omega),part_eq gc,base_address sm];rfl
  have tab : u (L.inAddrs (Mode.down add).tab) + u p.l * 393344 = tabPtr L p.l := by
    rw [tabTimes];rfl
  have sc : wide (shrw 32 (u t.1) 2) 8192 ||| partOffset t.1 = u (2048*t.1.val) := by
    rw [quarter gc,show (8192:UInt64) = u 8192 by rfl,wide_eq (by omega) (by decide),
      Nat.mul_comm (t.1.val/4),part_eq gc,combine]
    congr 1;omega
  have rd := initialLoad D t mem hc _ addr
  have save := saveLine (t := t) D (installed "smem" .line t.1 (p.prepare x t.1) y.mem)
  have wt := table_at (R := inputs blank) D mem t (p.inv_table t.1 hc) 0 (by decide)
    (fun _ => Or.inl)
  have done : ∃ z, Lane P t (inputs blank) y.mem dst a z
      (written (eight (cell "smem" .line t.1) t.2)) ∧ Abs z 66 (localSeed p L t) := by
    refine block ha (D.codeEq t) (D.window t) 41
      (each t.2 (initialWord p x t.1) ++ [p.q p.l]) (eight (cell "smem" .line t.1) t.2)
      (localSeed p L t) rfl
      (freeCells t (fun _ h s => s.free (h.resolve_right (fun b => b.elim))) .line) ?_
    ptx_trace And.intro (rd 0) <|
      And.intro (save 0) <|
      And.intro (rd 1) <|
      And.intro (save 1) <|
      And.intro (rd 2) <|
      And.intro (save 2) <|
      And.intro (rd 3) <|
      And.intro (save 3) <|
      And.intro (rd 4) <|
      And.intro (save 4) <|
      And.intro (rd 5) <|
      And.intro (save 5) <|
      And.intro (rd 6) <|
      And.intro (save 6) <|
      And.intro (rd 7) <|
      And.intro (save 7) <|
      And.intro (wt) <|
      And.intro (congrArg some tab) <|
      And.intro (Eq.refl (some (Line.number t.2 1))) <|
      And.intro (Eq.refl (some (Line.number t.2 2))) <|
      And.intro (Eq.refl (some (Line.number t.2 3))) <|
      And.intro (Eq.refl (some (u t.2))) <|
      And.intro (congrArg some (low32_ofNat (by omega : t.2.val < 2^32))) <|
      And.intro (Eq.refl (some (1024:UInt64))) <|
      And.intro (congrArg some (line_start t.2)) <|
      And.intro (congrArg some sc) <|
      And.intro (Eq.refl (some (p.q p.l))) <|
      And.intro (Eq.refl (some (Line.lo t.2))) <|
      expect (common p L t)
  obtain ⟨z,f,hz⟩ := done
  exact ⟨z,g.before f,hz⟩

theorem writeFirst (D : Device p P x L) (hc : c.val < 4*p.rows) :
    Finishes P c .line 3 (p.localInv x c) (p.localView x) 788 808
      (localRegs p L) (pre1 p L) := by
  intro t s M ht _ data hs
  change t.1 = c at ht
  subst c
  have addr : u L.scratchAddr + shl64 (u (2048*t.1.val) + u t.2) 3 =
      address (u L.scratchAddr) (Tile.line.word t.1 t.2) := by
    rw [← UInt64.ofNat_add,shift8 (by have := p.grid32 t.1;omega),Tile.line_word,
      Nat.mul_comm t.1.val];rfl
  have rd := sharedLine (t := t) D data
  have wr := saveFirst D M t hc _ addr
  refine block hs (D.codeEq t) (D.window t) 20 (each t.2 (p.localInv x t.1))
    (eight (globalCell .line 3 t.1) t.2) (pre1 p L t) rfl (freeStrip 3 rfl t .line) ?_
  ptx_trace And.intro (rd 0) <|
    And.intro (wr 0) <|
    And.intro (rd 1) <|
    And.intro (wr 1) <|
    And.intro (rd 2) <|
    And.intro (wr 2) <|
    And.intro (rd 3) <|
    And.intro (wr 3) <|
    And.intro (rd 4) <|
    And.intro (wr 4) <|
    And.intro (rd 5) <|
    And.intro (wr 5) <|
    And.intro (rd 6) <|
    And.intro (wr 6) <|
    And.intro (rd 7) <|
    And.intro (wr 7) <|
    expect (pre1 p L t)

theorem first (D : Device p P x L) {y : State (GridId p)}
    (stable : Stable P y.mem) (init : At c y 0 (initialRegs p)) :
    Result P c (firstRoute p c) 3 (p.localView x) 808 (pre1 p L) y := by
  unfold firstRoute
  split
  · rename_i hc
    exact Result.through (start := 66) (inv := true) D rfl (fun _ => hc) (fun _ h => h.elim)
      (by rfl) (by rfl) init stable
      (readFirst D stable hc) ditLine (writeFirst D hc)
  · exact inactive D stable init (by assumption)

end Down

end SigabaNeo.Lattices.GPU.Switching
