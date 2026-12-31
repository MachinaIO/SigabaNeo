import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeedRun

/-!
# Loading the tape word of one round of `white_kernel`

Instructions 25 to 30 form the address of word `base+round*32` of the tape
and load its 64 bits into register 32. The step applies to any lane state at
instruction 25 that holds the round, the lane offset and the tape pointer.
It writes registers 27 to 32 and keeps every other listed register.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ A X : SymRegs} {C : List PInstr}

/-- Registers 27 to 31 after the address computation of a round. -/
def address (coins base round : ℕ) : SymRegs :=
  [(31,addPtr coins (8*(base+round*32))),(30,u (8*(base+round*32))),(29,u (base+round*32)),
    (28,u (round*32)),(27,u (round*32))]

/-- Registers 27 to 32 once the tape word `v` is loaded. -/
def fetched (coins base round : ℕ) (v : UInt64) : SymRegs := (32,v)::address coins base round

/-- The round, the lane offset and the tape pointer that the step reads. -/
def operands (coins base round : ℕ) : SymRegs := [(24,u round),(21,u base),(6,u coins)]

theorem look_skip {a r : ℕ} {x : UInt64} (h : a ≠ r) : look ((a,x)::ρ) r = look ρ r := by
  rw [look]
  cases hb : Nat.beq a r
  · rfl
  · exact (h (Nat.eq_of_beq_eq_true hb)).elim

/-- The step leaves the registers outside 27 to 32 as listed before. -/
theorem fetched_keep {coins base round r : ℕ} {v : UInt64} (hr : r < 27 ∨ 32 < r) :
    look (fetched coins base round v ++ ρ) r = look ρ r := by
  simp only [fetched,address,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega)]

theorem held (h : Abs s pc ρ) (live : Live ρ A) : Abs s pc (A ++ ρ) :=
  h.sub fun r v hv => by
    rw [Roots.look_append] at hv
    cases hl : look A r with
    | none =>
      rw [hl] at hv
      exact hv
    | some y =>
      rw [hl] at hv
      cases hv
      exact live.sub r _ hl

theorem unheld (h : Abs s pc (X ++ (A ++ ρ))) (live : Live ρ A) : Abs s pc (X ++ ρ) :=
  h.sub fun r v hv => by
    rw [Roots.look_append] at hv
    rw [Roots.look_append,Roots.look_append]
    cases hx : look X r with
    | some y =>
      rw [hx] at hv
      exact hv
    | none =>
      rw [hx] at hv
      have old : look ρ r = some v := hv
      cases hl : look A r with
      | none => exact old
      | some y =>
        rw [live.sub r y hl] at old
        cases old
        rfl

/-- One unguarded scalar load. -/
theorem loadStep {sp : Win} {w d : ℕ} {a : Src Reg} {x v : UInt64} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.ld .weak sp w [d] a)) (hx : src ρ a = some x)
    (ld : Load (P.env t) R M sp w x.toNat v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,v)::ρ) :=
  ⟨_,Lane.load h.1 (by rw [hc,h.2.1]; exact hi) (src_ok h hw hx) ld,h.set d v⟩

private def raw (coins base round : ℕ) : SymRegs :=
  [(31,u coins + shl64 (u base + low32 (shl32 (u round) (UInt64.ofNat 5))) (UInt64.ofNat 3)),
    (30,shl64 (u base + low32 (shl32 (u round) (UInt64.ofNat 5))) (UInt64.ofNat 3)),
    (29,u base + low32 (shl32 (u round) (UInt64.ofNat 5))),
    (28,low32 (shl32 (u round) (UInt64.ofNat 5))),(27,shl32 (u round) (UInt64.ofNat 5))]

private theorem raw_eq {coins base round : ℕ} (hr : round < 2^27) :
    raw coins base round = address coins base round := by
  have r27 : shl32 (u round) (UInt64.ofNat 5) = u (round*32) := by
    rw [shl32,toNat_ofNat_lt (by omega)]
    change u (round <<< 5 % 2^32) = _
    rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have r28 : low32 (u (round*32)) = u (round*32) := low32_ofNat (by omega)
  have r29 : u base + u (round*32) = u (base+round*32) := (UInt64.ofNat_add _ _).symm
  have r30 : shl64 (u (base+round*32)) (UInt64.ofNat 3) = u (8*(base+round*32)) := by
    rw [shl64]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat']
    change ((base+round*32) % 2^64) <<< 3 % 2^64 % 2^64 = 8*(base+round*32) % 2^64
    rw [Nat.shiftLeft_eq]
    omega
  rw [raw,r27,r28,r29,r30]
  rfl

/-- Instructions 25 to 30 from any state holding the three operands. -/
theorem round {coins base k : ℕ} {v : UInt64}
    (hc : (P.env t).code = white_kernel.body) (hw : (P.env t).window = 0) (hk : k < 2^27)
    (h : Abs s 25 ρ) (live : Live ρ (operands coins base k))
    (ld : Load (P.env t) R M (.sp .global) 8 (addPtr coins (8*(base+k*32))).toNat v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 31 (fetched coins base k v ++ ρ) := by
  have he : Roots.exec ((white_kernel.body.drop 25).take 5) (operands coins base k) =
      some (raw coins base k ++ operands coins base k) := rfl
  rw [raw_eq hk] at he
  obtain ⟨a,first,ha⟩ := Roots.run (R := R) (M := M) (N := N) hc hw (held h live)
    (is := (white_kernel.body.drop 25).take 5) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)
  obtain ⟨z,last,hz⟩ := loadStep (R := R) (M := M) (N := N) (v := v) ha hc hw
    (sp := .sp .global) (w := 8) (d := 32) (a := .disp 31 64 0) rfl rfl ld
  have hz' : Abs z 31 (fetched coins base k v ++ (operands coins base k ++ ρ)) := hz
  exact ⟨z,first.before last,unheld hz' live⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
