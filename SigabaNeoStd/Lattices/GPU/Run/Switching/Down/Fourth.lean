import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.LastValues

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 52000
set_option maxHeartbeats 6000000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

theorem emit (D : Device p P x L) {M : Mem} (mem : Stable P M)
    (data : holds "smem" .line t.1 (p.localFwd x t.1) M) (hs : Abs s 4036 (beforeFlag p x L t)) :
    ∃ z, Lane P t (uses .line t.1) M (record M 6 (p.output x)) s z
      (written (eight (globalCell .line 6 t.1) t.2)) ∧ Abs z 4376 (statusRegs p L t) := by
  let N := record M 6 (p.output x)
  let R := uses .line t.1
  have rd := sharedLine (t := t) D data
  have src := readSource D mem t
  have wr := save D M t
  have free := freeStrip 6 rfl t .line
  cases add with
  | false =>
    have flag : look (beforeFlag p x L t) 2961 = some 1 := rfl
    obtain ⟨a,g,ha⟩ := taken (M := M) (N := N) (R := R) (dest := 4228)
      hs (D.codeEq t) rfl flag (by decide)
    obtain ⟨z,f,hz⟩ := block (M := M) (N := N) (R := R)
      ha (D.codeEq t) (D.window t) 148 (remaining p x t)
      (eight (globalCell .line 6 t.1) t.2) (statusRegs p L t) rfl free (by
        ptx_trace And.intro (wr 0) <|
          And.intro (rd 1) <| And.intro (src 1) <| And.intro (wr 1) <|
          And.intro (rd 2) <| And.intro (src 2) <| And.intro (wr 2) <|
          And.intro (rd 3) <| And.intro (src 3) <| And.intro (wr 3) <|
          And.intro (rd 4) <| And.intro (src 4) <| And.intro (wr 4) <|
          And.intro (rd 5) <| And.intro (src 5) <| And.intro (wr 5) <|
          And.intro (rd 6) <| And.intro (src 6) <| And.intro (wr 6) <|
          And.intro (rd 7) <| And.intro (src 7) <| And.intro (wr 7) <|
          expect (statusRegs p L t))
    exact ⟨z,g.before f,hz⟩
  | true =>
    have flag : look (beforeFlag p x L t) 2961 = some 0 := rfl
    obtain ⟨a,g,ha⟩ := fall (M := M) (N := N) (R := R) (dest := 4228)
      hs (D.codeEq t) rfl flag
    have extra := readQuad D mem t
    obtain ⟨b,f,hb⟩ := block (M := M) (N := N) (R := R)
      ha (D.codeEq t) (D.window t) 190 (remaining p x t)
      (eight (globalCell .line 6 t.1) t.2) (statusRegs p L t) rfl free (by
        ptx_trace And.intro (extra 0) <| And.intro (wr 0) <|
          And.intro (rd 1) <| And.intro (src 1) <| And.intro (extra 1) <| And.intro (wr 1) <|
          And.intro (rd 2) <| And.intro (src 2) <| And.intro (extra 2) <| And.intro (wr 2) <|
          And.intro (rd 3) <| And.intro (src 3) <| And.intro (extra 3) <| And.intro (wr 3) <|
          And.intro (rd 4) <| And.intro (src 4) <| And.intro (extra 4) <| And.intro (wr 4) <|
          And.intro (rd 5) <| And.intro (src 5) <| And.intro (extra 5) <| And.intro (wr 5) <|
          And.intro (rd 6) <| And.intro (src 6) <| And.intro (extra 6) <| And.intro (wr 6) <|
          And.intro (rd 7) <| And.intro (src 7) <| And.intro (extra 7) <| And.intro (wr 7) <|
          expect (statusRegs p L t))
    obtain ⟨z,k,hz⟩ := branch (M := M) (N := N) (R := R) (g := none) (dest := 4376)
      hb (D.codeEq t) rfl rfl
    exact ⟨z,g.before (f.after k free),hz⟩

theorem writeFourth (D : Device p P x L) :
    Finishes P c .line 6 (p.localFwd x c) (p.output x) 4009 4378
      (outputRegs p L) (pre4 p L) := by
  intro t s M ht mem data hs
  change t.1 = c at ht
  subst c
  obtain ⟨a,g,ha⟩ := lead (t := t) D mem data hs
  obtain ⟨b,f,hb⟩ := emit (t := t) D mem data ha
  obtain ⟨z,k,hz⟩ := straight (M := M) (N := record M 6 (p.output x)) (R := uses .line t.1)
    hb (D.codeEq t) (D.window t) 2 [] (pre4 p L t) rfl (by
      ptx_trace keepValues [u t.1,u p.grid,u L.statusAddr] <|
        And.intro (congrArg some (follower_eq t)) trivial)
  exact ⟨z,g.before (f.after k (freeStrip 6 rfl t .line)),hz⟩

theorem fourth (D : Device p P x L) {y : State (GridId p)}
    (mem : Stable P y.mem) (init : At c y 3218 (post3 p L))
    (data : ¬p.skip c → Contains .line 6 c (p.outerView x) y.mem) :
    Result P c (fourthRoute p c) 6 (p.output x) 4378 (pre4 p L) y := by
  have use : ¬p.skip c := fun h => h.elim
  rw [fourthRoute,ite_eq_right use]
  exact Result.through (start := 3268) (inv := false) D rfl (by simp [active])
    (fun _ h => strip.heap h _) rfl rfl init mem
    (readFourth D mem (data use)) difLine (writeFourth D)

end Down

end SigabaNeo.Lattices.GPU.Switching
