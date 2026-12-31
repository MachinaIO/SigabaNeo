import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformIndex

/-!
# Choosing the public or secret window in all four loop copies
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem goIf {pc dest p : ℕ} {ρ : SymRegs} {C : List PInstr} {M N : Mem} {R : WriteSet}
    (hc : (P.env t).code = C) (hi : C[pc]? = some (some (p,true),.bra dest))
    (sub : Live ((p,1)::ρ) ρ) : Jump P t R M N pc ((p,1)::ρ) dest ρ := by
  intro s hs
  obtain ⟨z,run,hz⟩ := taken (R := R) (M := M) (N := N) hs hc hi
    (v := 1) (by simp [look]) (by decide)
  exact ⟨z,run,hz.sub sub.sub⟩

theorem mainEnter (h : Ready P t key coins f) (hi : i+3 < 139264) (ha : i%4 = 0) :
    Steps P t key f 11 (base key coins i) 28 (pubWindow key coins i 0 27) := by
  let σ := (10,u (i/4))::pubRegs key coins i
  have small : i < 139264 := by omega
  have one : Steps P t key f 11 (base key coins i) 23 ((13,1)::σ) :=
    straightLine (n := 12) h.code h.win rfl
      ⟨congrArg some (mainTest small),rfl,rfl,rfl,rfl,congrArg some (mainAddr small _),trivial⟩
  have two : Steps P t key f 23 ((13,1)::σ) 25 σ := goIf h.code rfl (expect σ)
  exact one.attach (two.attach (straightLine (n := 3) h.code h.win rfl
    ⟨congrArg some (firstWindow small ha _),expect (pubRegs key coins i)⟩))

theorem secretEnter (h : Ready P t key coins f) (hi : i+3 < 4317184) :
    Steps P t key f 11 (base key coins (139264+i)) 54 (secRegs key coins i) := by
  have small : i < 4317184 := by omega
  have one : Steps P t key f 11 (base key coins (139264+i)) 24 (secRegs key coins i) :=
    straightLine (n := 13) h.code h.win rfl
      ⟨congrArg some (secretTestIdx small),rfl,rfl,rfl,congrArg some (shortWindow small _),
        congrArg some (secretAddr small _),trivial⟩
  exact one.attach (Jump.skip h.code rfl)

theorem testNext (hi : i+3 < 139264) (m : ℕ) (hm : m ≤ 3) :
    (if (low32 (u i + u m)).toNat % 2^32 < (139264 : UInt64).toNat % 2^32
     then (1 : UInt64) else 0) = 1 := by
  rw [nextIdx (by omega) (by omega)]
  exact mainTest (by omega)

theorem testNextShort (hi : i+3 < 4317184) (m : ℕ) (hm : m ≤ 3) :
    (if (low32 (u (139264+i) + u m)).toNat % 2^32 < (139264 : UInt64).toNat % 2^32
     then (1 : UInt64) else 0) = 0 := by
  rw [nextIdx (by omega) (by omega),Nat.add_assoc]
  exact secretTestIdx (by omega)

theorem mainNext1 (h : Ready P t key coins f) (hi : i+3 < 139264) :
    Steps P t key f 76 (pubRegs key coins i) 86 (pubWindow key coins i 1 63) := by
  let σ := (57,u (i+1))::pubRegs key coins i
  have one : Steps P t key f 76 (pubRegs key coins i) 81 ((60,1)::σ) :=
    straightLine (n := 5) h.code h.win rfl
      ⟨congrArg some (more (i := i) (by omega)),congrArg some (testNext hi 1 (by decide)),
        congrArg some (nextIdx (i := i) (m := 1) (by omega) (by decide)),expect (pubRegs key coins i)⟩
  have two : Steps P t key f 81 ((60,1)::σ) 83 σ := goIf h.code rfl (expect σ)
  exact one.attach (two.attach (straightLine (n := 3) h.code h.win rfl
    ⟨congrArg some (nextWindow (i := i+1) (by omega) _),expect (pubRegs key coins i)⟩))

theorem secretNext1 (h : Ready P t key coins f) (hi : i+3 < 4317184) :
    Steps P t key f 76 (secRegs key coins i) 112 (secRegs key coins i) := by
  have one : Steps P t key f 76 (secRegs key coins i) 82 (secRegs key coins i) :=
    straightLine (n := 6) h.code h.win rfl
      ⟨congrArg some (more (i := 139264+i) (by omega)),
        congrArg some (testNextShort hi 1 (by decide)),expect (secRegs key coins i)⟩
  exact one.attach (Jump.skip h.code rfl)

theorem mainNext2 (h : Ready P t key coins f) (hi : i+3 < 139264) :
    Steps P t key f 134 (pubRegs key coins i) 141 (pubWindow key coins i 2 97) := by
  let σ := (93,u (i+2))::pubRegs key coins i
  have one : Steps P t key f 134 (pubRegs key coins i) 136 ((94,1)::σ) :=
    straightLine (n := 2) h.code h.win rfl
      ⟨congrArg some (testNext hi 2 (by decide)),
        congrArg some (nextIdx (i := i) (m := 2) (by omega) (by decide)),expect (pubRegs key coins i)⟩
  have two : Steps P t key f 136 ((94,1)::σ) 138 σ := goIf h.code rfl (expect σ)
  exact one.attach (two.attach (straightLine (n := 3) h.code h.win rfl
    ⟨congrArg some (nextWindow (i := i+2) (by omega) _),expect (pubRegs key coins i)⟩))

theorem secretNext2 (h : Ready P t key coins f) (hi : i+3 < 4317184) :
    Steps P t key f 134 (secRegs key coins i) 171 (secWindow key coins i 2 114) := by
  have one : Steps P t key f 134 (secRegs key coins i) 137 (secRegs key coins i) :=
    straightLine (n := 3) h.code h.win rfl
      ⟨congrArg some (testNextShort hi 2 (by decide)),expect (secRegs key coins i)⟩
  have two : Steps P t key f 137 (secRegs key coins i) 167 (secRegs key coins i) :=
    Jump.skip h.code rfl
  have ptr := shortOffset (i := i) (by omega) coins.addr 2 4294549510 (by decide) rfl
  exact one.attach (two.attach (straightLine (n := 4) h.code h.win rfl
    ⟨congrArg some ptr,congrArg some ((congrArg (· + 5570560) ptr).trans (plusBlock _ _)),
      expect (secRegs key coins i)⟩))

theorem mainNext3 (h : Ready P t key coins f) (hi : i+3 < 139264) :
    Steps P t key f 193 (pubRegs key coins i) 200 (pubWindow key coins i 3 135) := by
  let σ := (131,u (i+3))::pubRegs key coins i
  have one : Steps P t key f 193 (pubRegs key coins i) 195 ((132,1)::σ) :=
    straightLine (n := 2) h.code h.win rfl
      ⟨congrArg some (testNext hi 3 (by decide)),
        congrArg some (nextIdx (i := i) (m := 3) (by omega) (by decide)),expect (pubRegs key coins i)⟩
  have two : Steps P t key f 195 ((132,1)::σ) 197 σ := goIf h.code rfl (expect σ)
  exact one.attach (two.attach (straightLine (n := 3) h.code h.win rfl
    ⟨congrArg some (nextWindow (i := i+3) (by omega) _),expect (pubRegs key coins i)⟩))

theorem secretNext3 (h : Ready P t key coins f) (hi : i+3 < 4317184) :
    Steps P t key f 193 (secRegs key coins i) 230 (secWindow key coins i 3 152) := by
  have one : Steps P t key f 193 (secRegs key coins i) 196 (secRegs key coins i) :=
    straightLine (n := 3) h.code h.win rfl
      ⟨congrArg some (testNextShort hi 3 (by decide)),expect (secRegs key coins i)⟩
  have two : Steps P t key f 196 (secRegs key coins i) 226 (secRegs key coins i) :=
    Jump.skip h.code rfl
  have ptr := shortOffset (i := i) (by omega) coins.addr 3 4294549513 (by decide) rfl
  exact one.attach (two.attach (straightLine (n := 4) h.code h.win rfl
    ⟨congrArg some ptr,congrArg some ((congrArg (· + 5570560) ptr).trans (plusBlock _ _)),
      expect (secRegs key coins i)⟩))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
