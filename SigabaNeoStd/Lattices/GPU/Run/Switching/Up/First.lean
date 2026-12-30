import SigabaNeoStd.Lattices.GPU.Run.Switching.LineIO
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.InverseLine

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000


namespace Up

open Coop
variable {e : ℕ} {p : Param (.up e)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.up e)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

private def startAddr (L : Layout (.up e)) (c j : ℕ) :=
  u (L.inAddrs (Mode.up e).src) +
    shl64 ((wide (u (c/4)) 8192 ||| partOffset c)+low32 (u j)) 3

theorem readFirst (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (hc : c.val < 4*p.rows) :
    Starts P c .line blank (p.prepare x c) 0 119 (initialRegs p) (localSeed p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  let j := p.invLimb t.1
  let val := initialWord p x t.1
  let dst := install "smem" .line t.1 (p.prepare x t.1) y.mem
  obtain ⟨a,g,ha⟩ := enterActive (R := inputs blank) (N := dst)
    D mem (fun _ => Or.inl) hc hs
  have gc := p.grid32 t.1
  have ptr : shl64 ((wide (u (t.1.val/4)) 8192 ||| partOffset t.1)+low32 (u t.2)) 3 =
      u (8*(2048*t.1.val+t.2.val)) := by
    have h := line_base gc t.2
    rwa [quarter gc] at h
  have addr : startAddr L t.1 t.2 =
      address (u (L.inAddrs (Mode.up e).src)) (8192*p.srcRow t.1+Tile.line.pos t.1 t.2) := by
    rw [startAddr,ptr,address]
    change _ = _ + u (8*(8192*(t.1.val/4)+Tile.line.pos t.1 t.2))
    simp only [Tile.pos];congr 2;omega
  have tab : u (L.inAddrs (Mode.up e).tab) + wide (u (t.1.val/4)) 393344 = tabPtr L j := by
    rw [tabScaled (by omega)];rfl
  have rd := initialLoad D t mem hc _ addr
  have wt (i : ℕ) (hi : i < 49168) := table_at (R := inputs blank) D mem t
    (p.inv_table t.1 hc) i hi (fun _ => Or.inl)
  have save (r : Fin 8) :
      Store (P.env t) dst (.sp .shared) 8
        (low32 (off (low32 (1024 + shl32 (u t.2) 3)) (2048*r.val))).toNat
        (reduce (p.q j) (val (pid t.2 r)*p.limb j 2-hi64 (val (pid t.2 r)) (p.limb j 3)*p.q j)).toNat
        (cell "smem" .line t.1 (pid t.2 r)) := by
    rw [reduce_eq]
    exact saveLine (t := t) D (installed "smem" .line t.1 (p.prepare x t.1) y.mem) r
  have done : ∃ z, Lane P t (inputs blank) y.mem dst a z
      (written (eight (cell "smem" .line t.1) t.2)) ∧ Abs z 119 (localSeed p L t) := by
    refine block ha (D.codeEq t) (D.window t) 95
      ([val t.2,p.limb j 3,p.limb j 2,p.q j] ++ (each t.2 val).tail ++ [p.q j])
      (eight (cell "smem" .line t.1) t.2) (localSeed p L t) rfl
      (freeCells t (fun _ h s => s.free (h.resolve_right (fun b => b.elim))) .line) ?_
    ptx_trace And.intro (rd 0) <|
      And.intro (wt 3 (by decide)) <|
      And.intro (wt 2 (by decide)) <|
      And.intro (wt 0 (by decide)) <|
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
      And.intro (wt 0 (by decide)) <|
      And.intro (congrArg some tab) <|
      And.intro (Eq.refl (some (Line.number t.2 1))) <|
      And.intro (Eq.refl (some (Line.number t.2 2))) <|
      And.intro (Eq.refl (some (Line.number t.2 3))) <|
      And.intro (Eq.refl (some (u t.2))) <|
      And.intro (congrArg some ptr) <|
      And.intro (Eq.refl (some (1024:UInt64))) <|
      And.intro (congrArg some (line_start t.2)) <|
      And.intro (Eq.refl (some (p.q j))) <|
      And.intro (Eq.refl (some (Line.lo t.2))) <|
      expect (common p L t)
  obtain ⟨z,f,hz⟩ := done
  exact ⟨z,g.before f,hz⟩

theorem writeFirst (D : Device p P x L) (hc : c.val < 4*p.rows) :
    Finishes P c .line 3 (p.localInv x c) (p.localView x) 841 859
      (localRegs p L) (pre1 p L) := by
  intro t s M ht _ data hs
  change t.1 = c at ht
  subst c
  have addr : u L.scratchAddr + u (8*(2048*t.1.val+t.2.val)) =
      address (u L.scratchAddr) (Tile.line.word t.1 t.2) := by
    rw [Tile.line_word,Nat.mul_comm t.1.val];rfl
  have rd := sharedLine (t := t) D data
  have wr := saveFirst D M t hc _ addr
  refine block hs (D.codeEq t) (D.window t) 18 (each t.2 (p.localInv x t.1))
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
    Result P c (firstRoute p c) 3 (p.localView x) 859 (pre1 p L) y := by
  unfold firstRoute
  split
  · rename_i hc
    exact Result.through (start := 119) (inv := true) D rfl (fun _ => hc) (fun _ h => h.elim)
      (by rfl) (by rfl) init stable
      (readFirst D stable hc) ditLine (writeFirst D hc)
  · exact inactive D stable init (by assumption)

end Up

end SigabaNeo.Lattices.GPU.Switching
