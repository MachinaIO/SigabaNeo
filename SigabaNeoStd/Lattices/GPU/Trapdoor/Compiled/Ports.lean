import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tree
import SigabaNeoStd.GPU.PTX.Block.WarpHandoff

/-!
# Register interfaces of the two warp trees
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

structure Ports where
  tid : Reg
  input : Stage
  partialSum : Stage
  reload : Stage
  result : Stage
  storeFlag : Reg
  warpFlag : Reg
  laneFlag : Reg
  original : Option Reg

/-- Some kernels narrow the saved thread identifier after the last shuffle. -/
def Ports.early (p : Ports) : Ports := {p with tid := p.original.getD p.tid}

def Ports.testLen (p : Ports) := if p.original.isSome then 3 else 2

def pins (p : Ports) (i : ℕ) (rs : SymRegs) : SymRegs := (p.tid,UInt64.ofNat i)::rs

def regs (p : Ports) (a : Stage) (i : ℕ) (v : ℤ) (rs : SymRegs) : SymRegs :=
  (a.low,UInt64.ofNat (lo v)) :: match a.high with
    | none => pins p i rs
    | some r => (r,UInt64.ofNat (hi v)) :: pins p i rs

def fixed (rs : SymRegs) : Bank := rs.map fun r => (r.1,const r.2.toNat)

def threadId (w : Fin 8) : Value := fun k => 32*w.val+k.val

def bank (p : Ports) (w : Fin 8) (rs : SymRegs) : Bank := (p.tid,threadId w) :: fixed rs

theorem fixed_words (rs : SymRegs) (k : Fin 32) : Warp.words (fixed rs) k = rs := by
  induction rs with
  | nil => rfl
  | cons h rs ih =>
    obtain ⟨r,x⟩ := h
    change (r,UInt64.ofNat x.toNat) :: Warp.words (fixed rs) k = _
    simp [ih]

theorem fixed_fits (rs : SymRegs) (k : Fin 32) : Fits (fixed rs) k := by
  intro v hv
  obtain ⟨⟨_,x⟩,_,rfl⟩ := List.mem_map.mp hv
  exact x.toNat_lt

variable {p : Ports} {a b : Stage} {C : List PInstr} {n m : ℕ} {P : Machine (Block.Threads n)}
    {c : Fin n} {w : Fin 8} {rs : SymRegs} {x : ℕ → ℤ}

theorem fits (p : Ports) (ha : a.saved = []) (w : Fin 8) (x : ℕ → ℤ) (rs : SymRegs)
    (k : Fin 32) : Fits (a.input x (bank p w rs)) k := by
  have ht : threadId w k < 2^64 := by unfold threadId;omega
  have h₀ : lower x k < 2^64 := by unfold lower lo; omega
  have h₁ : upper x k < 2^64 := by unfold upper hi; omega
  intro v h
  cases hh : a.high <;> simp only [Stage.input,Stage.pack,hh,ha,List.nil_append,bank,
    List.mem_cons] at h
  · rcases h with rfl|rfl|h
    · exact h₀
    · exact ht
    · exact fixed_fits _ _ _ h
  · rcases h with rfl|rfl|rfl|h
    · exact h₀
    · exact h₁
    · exact ht
    · exact fixed_fits _ _ _ h

theorem reg_words (p : Ports) (ha : a.saved = []) (w : Fin 8) (x : ℕ → ℤ) (rs : SymRegs)
    (k : Fin 32) :
    Warp.words (a.input x (bank p w rs)) k = regs p a (threadId w k) (x k) rs := by
  have f := fixed_words rs k
  unfold Warp.words at f
  cases hh : a.high <;>
    simp [Stage.input,Stage.pack,Warp.words,bank,hh,ha,regs,pins,f,lower,upper]

def Path (C : List PInstr) (ρ : Bank) (a b : Stage) (m : ℕ) :=
  ∃ ss, ss.length+1 = m ∧ Tree C ρ b (a::ss)

theorem Path.interval (h : Path C (bank p w rs) a b m) (geom : Geometry P)
    (code : ∀ t, (P.env t).code = C) (c : Fin n) (x : ℕ → ℤ) :
    Interval P c w a.pc (a.input x (bank p w rs)) b.pc
      (b.input (Reduction.warp m x) (bank p w rs)) := by
  obtain ⟨ss,rfl,ok⟩ := h
  exact ok.pause (full_warp geom c w) (fun t _ => code t) x

theorem numbering {t : Block.Threads n} (d : Geometry P) (h : warpOf c w t) :
    threadId w (P.env t).lane = t.2.val := by
  simp only [threadId,Env.lane,d.tid,← h.2]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
