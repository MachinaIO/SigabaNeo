import SigabaNeoStd.Lattices.GPU.Run.Switching.Index

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Both modules begin by reading the same argument block. The module
for extension reads its first parameter as a dword, the module for
dropping a limb reads its second parameter as a dword. -/

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {M N : Mem} {R : WriteSet} {a v w : ℕ} {sp : Win}

theorem Stable.load (mem : Stable P M) (inc : ∀ l, ro 1 l → R l)
    (h : Load (P.env t) (ro 1) P.init sp w a v) :
    Load (P.env t) R M sp w a v := h.transport inc mem

def checkReg : Mode → ℕ
  | .up _ => 18
  | .down _ => 21

def entryPC : Mode → ℕ
  | .up _ => 22
  | .down _ => 23

def firstPC : Mode → ℕ
  | .up _ => 24
  | .down _ => 25

def jumpPC : Mode → ℕ
  | .up _ => 858
  | .down _ => 807

def checkRegs (p : Param m) (L : Layout m) (t : GridId p) : SymRegs :=
  (checkReg m, if t.1.val < 4*p.rows then 1 else 0)::common p L t

theorem less32 {j k : ℕ} (hj : j < 2^32) (hk : k < 2^32) :
    (if (u j).toNat%2^32 < (u k).toNat%2^32 then (1:UInt64) else 0) =
    (if j < k then 1 else 0) := by
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]

theorem param32 (p : Param m) : low32 (u p.l) = u p.l := low32_ofNat (by have := p.l_small;omega)

theorem Param.grid32 (p : Param m) (c : Fin p.grid) : c.val < 2^32 := by have := p.small;omega

theorem tabShift {j : ℕ} (hj : j < 2^30) :
    shl64 (u (49168*j)) 3 = u (8*(49168*j)) := shift8 (by omega)

theorem tabWide {j : ℕ} (hj : j < 2^30) : wide (u j) 49168 = u (49168*j) := by
  rw [show (49168:UInt64) = u 49168 by rfl,wide_eq (by omega) (by decide),Nat.mul_comm]

theorem tabMul {j : ℕ} : u j * 49168 = u (49168*j) := by
  rw [show (49168:UInt64) = u 49168 by rfl,← UInt64.ofNat_mul,Nat.mul_comm]

theorem tabScaled {j : ℕ} (hj : j < 2^30) : wide (u j) 393344 = u (8*(49168*j)) := by
  rw [show (393344:UInt64) = u 393344 by rfl,wide_eq (by omega) (by decide)]
  congr 1;omega

theorem tabTimes {j : ℕ} : u j * 393344 = u (8*(49168*j)) := by
  rw [show (393344:UInt64) = u 393344 by rfl,← UInt64.ofNat_mul]
  congr 1;omega

theorem boot (D : Device p P x L) (mem : Stable P M) (inc : ∀ l, ro 1 l → R l)
    (hs : Abs s 0 (initialRegs p t)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (entryPC m) (checkRegs p L t) := by
  have X := D.view t
  have read {sp : Win} {w a v : ℕ} (r : Load (P.env t) (ro 1) P.init sp w a v) := mem.load (t := t) inc r
  have gc := p.grid32 t.1
  cases m with
  | up e =>
    have hl : p.l < 2^30 := p.rows_le
    have ct : t.1.val/4 < 2^30 := by omega
    have flag :
        (if (u t.1).toNat % 2^32 < (shl32 (low32 (u p.l)) 2).toNat % 2^32
          then (1:UInt64) else 0) = (if t.1.val < 4*p.rows then 1 else 0) := by
      rw [param32,shift4 hl,less32 gc (by omega)];rfl
    refine straight hs (D.codeEq t) (D.window t) 22
      [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,u L.scratchAddr,u L.statusAddr,
       low32 (u p.l),u e,u (L.inAddrs (Mode.up e).src),u (L.outAddrs 0),
       u (L.inAddrs (Mode.up e).tab)] (checkRegs p L t) rfl ?_
    exact ⟨read X.p0,read X.p1,read X.p2,read (D.heap t).param3,read X.p5,
      read (X.scalar32 0 (by simp [Dimensions.params])),read (X.scalar 1 (by simp [Dimensions.params])),
      read (X.input (Mode.up e).src),read (X.output 0),read (X.input (Mode.up e).tab),
      congrArg some flag,congrArg some (param32 p),rfl,rfl,rfl,
      congrArg some (show shl32 (low32 (u p.l)) 2 = u (4*p.l) by rw [param32,shift4 hl]),
      rfl,congrArg some (quarter gc),
      congrArg some (show low32 (shrw 32 (u t.1) 2) = u (t.1.val/4) by
        rw [quarter gc,low32_ofNat (by omega)]),
      congrArg some (show wide (shrw 32 (u t.1) 2) 49168 = u (49168*(t.1.val/4)) by
        rw [quarter gc,tabWide ct]),rfl,
      congrArg some (show u (L.inAddrs (Mode.up e).tab) +
          shl64 (wide (shrw 32 (u t.1) 2) 49168) 3 = tabPtr L (t.1.val/4) by
        rw [quarter gc,tabWide ct,tabShift ct];rfl),by live⟩
  | down add =>
    have hl : p.l < 2^30 := p.cols_le
    have small : (u p.l &&& 4294967295) = u p.l := by
      rw [and32,Nat.mod_eq_of_lt (by omega : p.l < 2^32)]
    have flag : (if (u t.1).toNat%2^32 < (8:UInt64).toNat%2^32 then (1:UInt64) else 0) =
        (if t.1.val < 4*p.rows then 1 else 0) := less32 gc (k := 8) (by decide)
    refine straight hs (D.codeEq t) (D.window t) 23
      [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,u L.scratchAddr,u L.statusAddr,
       u p.l,low32 (u add.toNat),u (L.inAddrs (Mode.down add).src),u (L.inAddrs (quad add)),
       u (L.outAddrs 0),u (L.inAddrs (Mode.down add).tab)] (checkRegs p L t) rfl ?_
    exact ⟨read X.p0,read X.p1,read X.p2,read (D.heap t).param3,read X.p5,
      read (X.scalar 0 (by simp [Dimensions.params])),read (X.scalar32 1 (by simp [Dimensions.params])),
      read (X.input (Mode.down add).src),read (X.input (quad add)),read (X.output 0),
      read (X.input (Mode.down add).tab),
      congrArg some flag,congrArg some small,congrArg some (param32 p),
      congrArg some (low32_ofNat (by cases add <;> decide : add.toNat < 2^32)),
      congrArg some (show low32 (low32 (u p.l)+1) = u (p.l+1) by
        rw [param32,show (1:UInt64) = u 1 by rfl,← UInt64.ofNat_add,low32_ofNat (by omega)]),
      rfl,rfl,rfl,rfl,
      congrArg some (show (u p.l &&& 4294967295)*49168 = u (49168*p.l) by rw [small,tabMul]),
      rfl,congrArg some (show u (L.inAddrs (Mode.down add).tab) +
        shl64 ((u p.l &&& 4294967295)*49168) 3 = tabPtr L p.l by
          rw [small,tabMul,tabShift hl];rfl),by live⟩

theorem enterActive (D : Device p P x L) (mem : Stable P M)
    (inc : ∀ l, ro 1 l → R l) (hc : t.1.val < 4*p.rows)
    (hs : Abs s 0 (initialRegs p t)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (firstPC m) (common p L t) := by
  obtain ⟨a,g,h⟩ := boot (N := N) D mem inc hs
  have reg : look (checkRegs p L t) (checkReg m) = some 1 := by
    rw [checkRegs,ite_eq_left hc];cases m <;> rfl
  obtain ⟨z,r,hz⟩ := taken (N := N) (M := M) (R := R) (dest := firstPC m)
    h (D.codeEq t) (by cases m <;> rfl) reg (by decide)
  exact ⟨z,g.before r,hz.sub (by
    have sub : Live (checkRegs p L t) (common p L t) := by cases m <;> live
    exact sub.sub)⟩

def firstEnd : Mode → ℕ
  | .up _ => 859
  | .down _ => 808

theorem skipFirst (D : Device p P x L) (mem : Stable P M)
    (hc : ¬t.1.val < 4*p.rows) (hs : Abs s 0 (initialRegs p t)) :
    ∃ z, Lane P t (ro 1) M M s z blank ∧ Abs z (firstEnd m) (pre1 p L t) := by
  obtain ⟨a,g,h⟩ := boot (N := M) D mem (fun _ => id) hs
  have reg : look (checkRegs p L t) (checkReg m) = some 0 := by
    rw [checkRegs,ite_eq_right hc];cases m <;> rfl
  obtain ⟨b,f,hb⟩ := fall (R := ro 1) (M := M) (N := M) (dest := firstPC m)
    h (D.codeEq t) (by cases m <;> rfl) reg
  obtain ⟨j,k,hj⟩ := branch (R := ro 1) (M := M) (N := M) (g := none)
    (dest := jumpPC m) hb (D.codeEq t) (by cases m <;> rfl) rfl
  obtain ⟨z,r,hz⟩ := straight (R := ro 1) (M := M) (N := M) hj (D.codeEq t)
    (D.window t) 1 [] (pre1 p L t) (by cases m <;> rfl) (by cases m <;> live)
  exact ⟨z,g.before (f.before (k.before r)),by cases m <;> exact hz⟩

end SigabaNeo.Lattices.GPU.Switching
