import SigabaNeoStd.Lattices.GPU.Run.Switching.Output
import SigabaNeoStd.Lattices.GPU.Run.Switching.Down.ForwardLine

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 52000
set_option maxHeartbeats 6000000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def sourceIndex (p : Param (.down add)) (c : ℕ) := p.row c*(p.l+1)+p.col c
def baseIndex (p : Param (.down add)) (c : ℕ) := (p.row c+1)*p.l+p.col c

theorem bounds (p : Param (.down add)) (c : Fin p.grid) :
    sourceIndex p c < 2*(p.l+1) ∧ baseIndex p c < 3*p.l := by
  have hr : p.row c < 2 := p.row_lt c
  have hj : p.col c < p.l := p.col_lt c
  have e : p.row c = 0 ∨ p.row c = 1 := by omega
  rcases e with e|e <;> simp only [sourceIndex,baseIndex,e,Nat.zero_mul,Nat.one_mul,
    Nat.add_mul] <;> omega

def quadBase (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) :=
  address (u (L.inAddrs (quad add))) (8192*baseIndex p t.1+2048*(t.1.val%4))

private def setup (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p)
    (ptr : UInt64) : SymRegs :=
  (2954,ptr)::
  (2953,p.q (p.col t.1))::
  (2955,p.limb (p.col t.1) 8)::
  (2956,p.limb (p.col t.1) 9)::
  (2957,p.limb (p.col t.1) 6)::
  (2958,p.limb (p.col t.1) 7)::
  (2960,u (2048*(t.1.val%4)))::
  (2961,if add then 0 else 1)::
  post3 p L t

private theorem base_eq (p : Param (.down add)) (L : Layout (.down add)) (t : GridId p) :
    u (L.inAddrs (quad add)) + shl64
      (shl64 (u p.l * low32 (low32 (u (p.row t.1)+1)) + u (p.col t.1)) 13 |||
        u (2048*(t.1.val%4))) 3 = quadBase p L t := by
  have hr : p.row t.1 < 2 := p.row_lt t.1
  have hl := p.l_small
  have h : (p.row t.1+1)*p.l+p.col t.1 < 3*p.l := (bounds p t.1).2
  rw [show (1:UInt64) = u 1 by rfl,← UInt64.ofNat_add,low32_ofNat (by omega),
    low32_ofNat (by omega),← UInt64.ofNat_mul,Nat.mul_comm p.l,← UInt64.ofNat_add,
    shift8192 (by omega),combine,shift8 (by omega)]
  rfl

private theorem enter {M N : Mem} {R : WriteSet} (D : Device p P x L)
    (mem : Stable P M) (inc : ∀ l, ro 1 l → R l) (hs : Abs s 3218 (post3 p L t)) :
    ∃ a, Lane P t R M N s a blank ∧
      Abs a 3239 (setup p L t (if add then quadBase p L t else 0)) := by
  let j := p.col t.1
  have wt (i : ℕ) (hi : i < 49168) := table_at D mem t (p.col_table t.1) i hi inc
  have checked : ∃ a, Lane P t R M N s a blank ∧ Abs a 3230 (setup p L t 0) := by
    refine straight hs (D.codeEq t) (D.window t) 12
      [p.q j,p.limb j 8,p.limb j 9,p.limb j 6,p.limb j 7] (setup p L t 0) rfl ?_
    cases add <;>
      ptx_trace And.intro (Eq.refl (some (0:UInt64))) <| And.intro (wt 0 (by decide)) <|
        And.intro (wt 8 (by decide)) <| And.intro (wt 9 (by decide)) <|
        And.intro (wt 6 (by decide)) <| And.intro (wt 7 (by decide)) <|
        keepValues [0,p.q j,p.limb j 8,p.limb j 9,p.limb j 6,p.limb j 7] <|
        And.intro (congrArg some (part_eq' t.1)) <|
        expect ((setup p L t 0).drop 7)
  obtain ⟨a,g,ha⟩ := checked
  cases add with
  | false =>
    have flag : look (setup p L t 0) 2961 = some 1 := rfl
    obtain ⟨z,f,hz⟩ := taken (M := M) (N := N) (R := R) (dest := 3239)
      ha (D.codeEq t) rfl flag (by decide)
    exact ⟨z,g.before f,hz⟩
  | true =>
    have flag : look (setup p L t 0) 2961 = some 0 := rfl
    obtain ⟨b,f,hb⟩ := fall (M := M) (N := N) (R := R) (dest := 3239)
      ha (D.codeEq t) rfl flag
    obtain ⟨z,k,hz⟩ := straight (M := M) (N := N) (R := R) hb (D.codeEq t)
      (D.window t) 8 [] (setup p L t (quadBase p L t)) rfl (by
        ptx_trace And.intro (congrArg some (base_eq p L t)) (expect (setup p L t 0).tail))
    exact ⟨z,g.before (f.before k),hz⟩

theorem readFourth (D : Device p P x L) {y : State (GridId p)} (mem : Stable P y.mem)
    (data : Contains .line 6 c (p.outerView x) y.mem) :
    Starts P c .line (strip .line 6 c) (pendingOutput p x c)
      3218 3268 (post3 p L) (outputSeed p L) y := by
  intro t s ht hs
  change t.1 = c at ht
  subst c
  let val := pendingOutput p x t.1
  let dst := install "smem" .line t.1 val y.mem
  let R := inputs (strip .line 6 t.1)
  obtain ⟨a,g,ha⟩ := enter (N := dst) (R := R) D mem (fun _ => Or.inl) hs
  have ptr := outBase_eq L t
  rw [part,part_eq'] at ptr
  have rd (r : Fin 8) :
      Load (P.env t) R y.mem .generic 8 (off (u (L.outAddrs 0) +
        shl64 ((wide (shrw 32 (u t.1) 2) 8192 ||| u (2048*(t.1.val%4))) + low32 (u t.2)) 3)
        (2048*r.val)).toNat (val (pid t.2 r)).toNat := by
    rw [ptr];exact loadLast (t := t) D data r
  have wr := saveLine (t := t) D (installed "smem" .line t.1 val y.mem)
  have wt := table_at (R := R) D mem t (p.col_table t.1) 0 (by decide) (fun _ => Or.inl)
  have h : low32 (u t.2) = u t.2 := low32_ofNat (by omega)
  have done : ∃ z, Lane P t R y.mem dst a z (written (eight (cell "smem" .line t.1) t.2)) ∧
      Abs z 3268 (outputSeed p L t) := by
    refine block ha (D.codeEq t) (D.window t) 29 (each t.2 val ++ [p.q (p.col t.1)])
      (eight (cell "smem" .line t.1) t.2) (outputSeed p L t) rfl (freeCells t (freeLast t) .line) ?_
    ptx_trace pair8 rd wr <| And.intro wt <| And.intro (congrArg some ptr) <|
      keepValues [u t.2,1024] <| And.intro (congrArg some (line_start t.2)) <|
      keepValues (((outputSeed p L t).drop 4 |>.take 9).map Prod.snd) <|
      And.intro (congrArg some h) <| expect (post3 p L t)
  obtain ⟨z,f,hz⟩ := done
  exact ⟨z,g.before f,hz⟩

end Down

end SigabaNeo.Lattices.GPU.Switching
