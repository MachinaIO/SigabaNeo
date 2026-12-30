import SigabaNeoStd.Lattices.GPU.Run.Switching.Lift

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! Split the grid coordinate by unsigned division. A diagonal tile
of modulus extension bypasses the transform. A tile in the two-row
drop grid always enters it. -/

def launchPC : Mode → ℕ
  | .up _ => 1920
  | .down _ => 1927

def gatePC : Mode → ℕ
  | .up _ => 1930
  | .down _ => 1937

def branchPC : Mode → ℕ
  | .up _ => 3164
  | .down _ => 3199

def guardReg : Mode → ℕ
  | .up _ => 1778
  | .down _ => 1781

def choice (p : Param m) (L : Layout m) (t : GridId p) :=
  (guardReg m,bit (p.skip t.1))::startRegs p L t

def residual (p : Param m) (c : Fin p.grid) :=
  low32 (u (c.val/4)-low32 (u (p.row c)*u p.cols))

theorem residual_eq (p : Param m) (c : Fin p.grid) : residual p c = u (p.col c) := by
  have h : p.row c * p.cols + p.col c = c.val/4 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have gc := p.grid32 c
  rw [residual,← UInt64.ofNat_mul,low32_ofNat (by omega),
    ← UInt64.ofNat_sub (by omega),show c.val/4 - p.row c*p.cols = p.col c by omega,
    low32_ofNat (by omega)]

theorem quotient_eq (p : Param m) (c : Fin p.grid) :
    u (c.val/4) / u p.cols = u (p.row c) := by
  have := p.grid32 c
  have := p.cols_le
  exact (UInt64.ofNat_div (by omega) (by omega)).symm

theorem word32 {i : ℕ} (h : i < 2^30) : (u i).toNat % 2^32 = i := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]

def flags (p : Param m) (c : Fin p.grid) :=
  bit ((residual p c).toNat % 2^32 = (u (p.row c)).toNat % 2^32)

theorem flags_eq (p : Param m) (c : Fin p.grid) :
    flags p c = bit (p.row c = p.col c) := by
  rw [flags,residual_eq,word32 (p.col_le c),word32 (p.row_le c)]
  unfold bit
  split_ifs <;> first | rfl | omega

def outside (p : Param m) (c : Fin p.grid) :=
  bit ((u p.l).toNat % 2^32 ≤ (u (p.row c)).toNat % 2^32)

theorem withinUp {e : ℕ} (p : Param (.up e)) (c : Fin p.grid) : outside p c = 0 := by
  have h : p.row c < p.l := p.row_lt c
  rw [outside,word32 (show p.l < 2^30 from p.rows_le),word32 (p.row_le c)]
  exact ite_eq_right (by omega)

theorem selectUp {e : ℕ} (p : Param (.up e)) (c : Fin p.grid) :
    ((outside p c ||| flags p c) &&& 1) = bit (p.skip c) := by
  rw [withinUp,flags_eq]
  change ((0 ||| bit (p.row c = p.col c)) &&& 1) = bit (p.row c = p.col c)
  by_cases h : p.row c = p.col c
  · rw [show bit (p.row c = p.col c) = 1 from ite_eq_left h];rfl
  · rw [show bit (p.row c = p.col c) = 0 from ite_eq_right h];rfl

theorem selectDown {add : Bool} (p : Param (.down add)) (c : Fin p.grid) :
    bit ((1:UInt64).toNat % 2^32 < (u (p.row c)).toNat % 2^32) = bit (p.skip c) := by
  rw [word32 (p.row_le c)]
  have h : p.row c < 2 := p.row_lt c
  change bit (1 < p.row c) = bit False
  rw [show bit (1 < p.row c) = 0 from ite_eq_right (by omega)]
  rfl

theorem colAddress (p : Param m) (L : Layout m) (c : Fin p.grid) :
    u (L.inAddrs m.tab) + shl64 (wide (residual p c) 49168) 3 = tabPtr L (p.col c) := by
  rw [residual_eq,tabWide (p.col_le c),tabShift (p.col_le c)]
  rfl

variable {M N : Mem} {R : WriteSet}

theorem splitGrid (D : Device p P x L) (hs : Abs s (launchPC m) (post2 p L t)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (gatePC m) (choice p L t) := by
  have gc := p.grid32 t.1
  have cc := p.cols_le
  have h1 : (u (t.1.val/4)).toNat < 2^32 := by rw [toNat_ofNat_lt (by omega)];omega
  have h2 : (u p.cols).toNat < 2^32 := by rw [toNat_ofNat_lt (by omega)];omega
  have h3 : 0 < (u p.cols).toNat := by rw [toNat_ofNat_lt (by omega)];exact p.cols_pos
  have loc : wide (residual p t.1) 49168 = u (49168*p.col t.1) := by
    rw [residual_eq,tabWide (p.col_le t.1)]
  have ptr := colAddress p L t.1
  cases m with
  | up e =>
    obtain ⟨j,g,hj⟩ := unsigned (R := R) (M := M) (N := N)
      hs (D.codeEq t) true 32 1769 19 1768 (u (t.1.val/4)) (u p.cols) rfl rfl rfl h1 h2 h3
    rw [ite_eq_left (by rfl),quotient_eq] at hj
    obtain ⟨z,f,hz⟩ := straight (R := R) (M := M) (N := N) hj (D.codeEq t) (D.window t)
      9 [] (choice p L t) rfl (by
        ptx_trace And.intro (congrArg some (selectUp p t.1)) <|
          keepValues [u L.scratchAddr,u t.2,low32 (u t.1 &&& 3),
            u (L.inAddrs (Mode.up e).src),u (L.outAddrs 0),u (L.inAddrs (Mode.up e).tab),
            Coop.follower t,u (p.row t.1)] <|
          And.intro (congrArg some (withinUp p t.1)) <|
          And.intro (congrArg some (flags_eq p t.1)) <|
          And.intro (congrArg some loc) <| And.intro (congrArg some ptr) <|
          expect (statusRegs p L t))
    exact ⟨z,g.before f,hz⟩
  | down add =>
    obtain ⟨u',g,hu⟩ := straight (R := R) (M := M) (N := N) hs (D.codeEq t) (D.window t)
      1 [] ((1776,u (t.1.val/4))::post2 p L t) rfl ⟨congrArg some (quarter gc),by live⟩
    obtain ⟨j,f,hj⟩ := unsigned (R := R) (M := M) (N := N)
      hu (D.codeEq t) true 32 1777 1776 12 (u (t.1.val/4)) (u p.cols) rfl rfl rfl h1 h2 h3
    rw [ite_eq_left (by rfl),quotient_eq] at hj
    have ext : low32 (residual p t.1) = u (p.col t.1) := by
      rw [residual_eq,low32_ofNat (by have := p.col_le t.1;omega)]
    obtain ⟨z,k,hz⟩ := straight (R := R) (M := M) (N := N) hj (D.codeEq t) (D.window t)
      8 [] (choice p L t) rfl (by
        ptx_trace And.intro (congrArg some (selectDown p t.1)) <|
          keepValues [u L.scratchAddr,u t.2,low32 (u t.1 &&& 3),u p.l,u add.toNat,u (p.l+1),
            u (L.inAddrs (Mode.down add).src),u (L.inAddrs (quad add)),u (L.outAddrs 0),
            u (L.inAddrs (Mode.down add).tab),u (p.row t.1)] <|
          And.intro (congrArg some ext) <| And.intro (congrArg some loc) <|
          And.intro (congrArg some ptr) <| expect (statusRegs p L t))
    exact ⟨z,g.before (f.before k),hz⟩

theorem enter (D : Device p P x L) (hs : Abs s (launchPC m) (post2 p L t))
    (active : ¬p.skip t.1) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (before m 0) (startRegs p L t) := by
  obtain ⟨a,g,h⟩ := splitGrid (R := R) (M := M) (N := N) D hs
  have reg : look (choice p L t) (guardReg m) = some 0 := by
    rw [choice,show bit (p.skip t.1) = 0 from ite_eq_right active]
    cases m <;> rfl
  obtain ⟨z,k,hz⟩ := fall (R := R) (M := M) (N := N) (dest := branchPC m)
    h (D.codeEq t) (by cases m <;> rfl) reg
  have sub : Live (choice p L t) (startRegs p L t) := by cases m <;> live
  rw [show before m 0 = gatePC m+1 by cases m <;> rfl]
  exact ⟨z,g.before k,hz.sub sub.sub⟩

end Lift

end SigabaNeo.Lattices.GPU.Switching
