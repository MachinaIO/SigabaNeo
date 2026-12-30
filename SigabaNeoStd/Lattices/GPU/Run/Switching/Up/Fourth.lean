import SigabaNeoStd.Lattices.GPU.Run.Switching.Output
import SigabaNeoStd.Lattices.GPU.Run.Switching.Up.ForwardLine

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000


namespace Up

open Coop
variable {e : ℕ} {p : Param (.up e)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.up e)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

private def dispatch (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) :=
  (2919,u (2048*(t.1.val%4)))::(2921,u t.2)::(2924,outBase L p t)::post3 p L t

private theorem start {R : WriteSet} {M N : Mem} (D : Device p P x L)
    (hs : Abs s 3180 (post3 p L t)) :
    ∃ a, Lane P t R M N s a blank ∧ Abs a 3193 (dispatch p L t) := by
  have h : low32 (u t.2) = u t.2 := low32_ofNat (by omega)
  refine straight hs (D.codeEq t) (D.window t) 13 [] (dispatch p L t) rfl ?_
  ptx_trace And.intro (Eq.refl (some (0:UInt64))) <|
    And.intro (congrArg some (part_eq' t.1)) <| And.intro (congrArg some h) <|
    And.intro (congrArg some (outBase_eq L t)) <| expect (post3 p L t)

private def srcAddr (p : Param (.up e)) (L : Layout (.up e)) (t : GridId p) :=
  u (L.inAddrs (Mode.up e).src) +
    shl64 ((wide (u (p.row t.1)) 8192 ||| u (2048*(t.1.val%4))) + u t.2) 3

private def source (p : Param (.up e)) (x : Data) (c i : ℕ) :=
  x.src (8192*p.row c+Tile.line.pos c i)

private theorem readDiag (D : Device p P x L) {M : Mem} (stable : Stable P M)
    (t : GridId p) (r : Fin 8) :
    Load (P.env t) (ro 1) M .generic 8 (off (srcAddr p L t) (2048*r.val)).toNat
      (source p x t.1 (pid t.2 r)).toNat := by
  have row := p.row_le t.1
  have b := base_address (show p.row t.1 < 2^32 by omega) t.1 t.2
  rw [low32_ofNat (by omega)] at b
  have eq : srcAddr p L t =
      address (u (L.inAddrs (Mode.up e).src)) (8192*p.row t.1+Tile.line.pos t.1 t.2) := by
    rw [srcAddr,show (8192:UInt64) = u 8192 by rfl,wide_eq (by omega) (by decide),
      Nat.mul_comm (p.row t.1),b];rfl
  rw [eq,line_pos]
  have h : p.row t.1 < p.l := p.row_lt t.1
  have hi := Tile.line.pos_lt t.1 (pid8_lt t.2 r.isLt)
  have bound : 8192*p.row t.1+Tile.line.pos t.1 (pid t.2 r) < p.srcLen := by
    change _ < 8192*(3*p.l);omega
  exact D.source stable t bound (fun _ => id)

theorem diagonal (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (init : At c y 3180 (post3 p L)) (hc : p.skip c) :
    Result P c .direct 6 (p.output x) 4054 (pre4 p L) y := by
  refine Result.direct D rfl rfl init ?_
  intro t s ht hs
  change t.1 = c at ht
  subst c
  change p.row t.1 = p.col t.1 at hc
  let N := record y.mem 6 (p.output x)
  let j := p.col t.1
  let val := source p x t.1
  obtain ⟨a,g,ha⟩ := start (M := y.mem) (N := N) (R := ro 1) D hs
  have flag : look (dispatch p L t) 1774 = some 1 := by
    simp only [dispatch,post3,pre3,pairRegs,ite_eq_left hc];rfl
  obtain ⟨b,f,hb⟩ := taken (M := y.mem) (N := N) (R := ro 1) (dest := 3195)
    ha (D.codeEq t) rfl flag (by decide)
  have wt (i : ℕ) (hi : i < 49168) :=
    table_at (R := ro 1) D mem t (p.col_table t.1) i hi (fun _ => id)
  have rd := readDiag D mem t
  have wr (r : Fin 8) := saveLast D y.mem t r
    (reduce (p.q j) (val (pid t.2 r)*p.limb j 2 - hi64 (val (pid t.2 r)) (p.limb j 3)*p.q j))
    (by rw [reduce_eq,Param.result,Param.finish,ite_eq_left hc];rfl)
  have free : ∀ l, written (eight (globalCell .line 6 t.1) t.2) l → ¬ro 1 l :=
    fun l h z => freeStrip 6 rfl t .line l h (.inl z)
  obtain ⟨u',k,hu⟩ := block (M := y.mem) (N := N) (R := ro 1)
    hb (D.codeEq t) (D.window t) 80
    ([p.q j,val t.2,p.limb j 3,p.limb j 2] ++ (each t.2 val).tail)
    (eight (globalCell .line 6 t.1) t.2) (pre4 p L t) rfl free (by
      ptx_trace And.intro (wt 0 (by decide)) <| And.intro (rd 0) <|
        And.intro (wt 3 (by decide)) <| And.intro (wt 2 (by decide)) <| And.intro (wr 0) <|
        And.intro (rd 1) <| And.intro (wr 1) <|
        And.intro (rd 2) <| And.intro (wr 2) <|
        And.intro (rd 3) <| And.intro (wr 3) <|
        And.intro (rd 4) <| And.intro (wr 4) <|
        And.intro (rd 5) <| And.intro (wr 5) <|
        And.intro (rd 6) <| And.intro (wr 6) <|
        And.intro (rd 7) <| And.intro (wr 7) <|
        expect (pre4 p L t))
  obtain ⟨z,o,hz⟩ := branch (M := y.mem) (N := N) (R := ro 1) (g := none) (dest := 4054)
    hu (D.codeEq t) rfl rfl
  exact ⟨z,g.before (f.before (k.after o free)),hz⟩

theorem readFourth (D : Device p P x L) {y : State (GridId p)} (mem : Stable P y.mem)
    (hc : ¬p.skip c) (data : Contains .line 6 c (p.outerView x) y.mem) :
    Starts P c .line (strip .line 6 c) (pendingOutput p x c)
      3180 3297 (post3 p L) (outputSeed p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  change ¬p.row t.1 = p.col t.1 at hc
  let val := pendingOutput p x t.1
  let dst := install "smem" .line t.1 val y.mem
  let R := inputs (strip .line 6 t.1)
  obtain ⟨a,g,ha⟩ := start (M := y.mem) (N := dst) (R := R) D hs
  have flag : look (dispatch p L t) 1774 = some 0 := by
    simp only [dispatch,post3,pre3,pairRegs,ite_eq_right hc];rfl
  obtain ⟨b,f,hb⟩ := fall (M := y.mem) (N := dst) (R := R) (dest := 3195)
    ha (D.codeEq t) rfl flag
  obtain ⟨d,k,hd⟩ := branch (M := y.mem) (N := dst) (R := R) (g := none) (dest := 3276)
    hb (D.codeEq t) rfl rfl
  have rd := loadLast (t := t) D data
  have wr := saveLine (t := t) D (installed "smem" .line t.1 val y.mem)
  have wt := table_at (R := R) D mem t (p.col_table t.1) 0 (by decide) (fun _ => Or.inl)
  have done : ∃ z, Lane P t R y.mem dst d z (written (eight (cell "smem" .line t.1) t.2)) ∧
      Abs z 3297 (outputSeed p L t) := by
    refine block hd (D.codeEq t) (D.window t) 21 (each t.2 val ++ [p.q (p.col t.1)])
      (eight (cell "smem" .line t.1) t.2) (outputSeed p L t) rfl (freeCells t (freeLast t) .line) ?_
    ptx_trace pair8 rd wr <| And.intro wt <|
      keepValues [outBase L p t,u t.2,1024] <| And.intro (congrArg some (line_start t.2)) <|
      And.intro (Eq.refl (some (p.q (p.col t.1)))) <| expect (post3 p L t)
  obtain ⟨z,o,hz⟩ := done
  exact ⟨z,g.before (f.before (k.before o)),hz⟩

theorem writeFourth (D : Device p P x L) (hc : ¬p.skip c) :
    Finishes P c .line 6 (p.localFwd x c) (p.output x) 4038 4054
      (outputRegs p L) (pre4 p L) := by
  intro t s M ht _ data hs
  change t.1 = c at ht
  subst c
  change ¬p.row t.1 = p.col t.1 at hc
  have rd := sharedLine (t := t) D data
  have wr (r : Fin 8) := saveLast D M t r (p.localFwd x t.1 (pid t.2 r))
    (by rw [Param.result,Param.finish,ite_eq_right hc])
  refine block hs (D.codeEq t) (D.window t) 16 (each t.2 (p.localFwd x t.1))
    (eight (globalCell .line 6 t.1) t.2) (pre4 p L t) rfl (freeStrip 6 rfl t .line) ?_
  ptx_trace pair8 rd wr (expect (pre4 p L t))

theorem fourth (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (init : At c y 3180 (post3 p L))
    (data : ¬p.skip c → Contains .line 6 c (p.outerView x) y.mem) :
    Result P c (fourthRoute p c) 6 (p.output x) 4054 (pre4 p L) y := by
  unfold fourthRoute
  split
  · exact diagonal D mem init (by assumption)
  · rename_i hc
    exact Result.through (start := 3297) (inv := false) D rfl (by simp [active])
      (fun _ h => strip.heap h _) rfl rfl init mem
      (readFourth D mem hc (data hc)) difLine (writeFourth D hc)

end Up

end SigabaNeo.Lattices.GPU.Switching
