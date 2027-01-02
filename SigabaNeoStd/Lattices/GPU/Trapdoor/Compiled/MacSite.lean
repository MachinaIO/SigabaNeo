import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffSeed

/-!
# Registers of the two products in the device cutoff
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

set_option exponentiation.threshold 1024

variable {p : Shape} {d : Data p} {s : Thread}

def square : Shape := ⟨14,none⟩
def scale : Shape := ⟨8,some piUp⟩

/-- Offset of the first instruction and register offsets of a copy of
the inlined device function. -/
structure Site where
  entryPc : ℕ
  base : Reg

def Site.limb (c : Site) (j : ℕ) : Reg :=
  c.base + (if j < 8 then 454 + 3*j else if j = 8 then 477 else
    if j = 13 then 478 else 492-j)

def Site.counter (c : Site) : Reg := c.base + 479

def Site.sqPermit (c : Site) (r : Reg) :=
  decide (c.base+454 ≤ r ∧ r ≠ c.counter)

def Site.sqInput (c : Site) : File :=
  (List.range 14).map fun j => (c.limb j,.raw j)

def Site.sqOutput (c : Site) : File :=
  (List.range 14).map fun j => (c.limb j,if j = 13 then .old 14 13 else .cell 13 (j+1))

def Site.qWord (c : Site) (j : ℕ) : Reg :=
  c.base + if j = 0 then 99 else 91-j

def Site.piWord (c : Site) (j : ℕ) : Reg :=
  c.base + if j = 7 then 421 else 380 + 6*j

def Site.piInput (c : Site) : File :=
  (List.range 8).map fun j => (c.qWord j,.digit j)

def Site.piOutput (c : Site) : File :=
  (List.range 8).map fun j => (c.piWord j,.out 7 j)

def Site.piPermit (c : Site) (r : Reg) := decide (c.base+126 ≤ r)

def Site.checked (c : Site) (C : List PInstr) :=
  verifies scale c.piPermit C (c.entryPc+95) 296 c.piInput c.piOutput &&
  verifies square c.sqPermit C (c.entryPc+489) 848 c.sqInput c.sqOutput

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr}

private theorem file {n : ℕ} {r : ℕ → Reg} {v : ℕ → Tag} :
    Reads d s ((List.range n).map fun i => (r i,v i)) ↔
      ∀ i < n, s.regs (r i) = some (value d (v i)) := by
  constructor
  · exact fun h i hi => h _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h a b e
    obtain ⟨i,hi,h'⟩ := List.mem_map.mp e
    cases h'
    exact h i (List.mem_range.mp hi)

theorem Site.scale_run {r : ℕ} (ok : c.checked C = true)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.entryPc+95)
    (inputs : ∀ i < 8, s.regs (c.qWord i) = some (Fixed.word (Fixed.add 8 r 1) i)) :
    ∃ z w, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.entryPc+391 ∧
      Cutoff.Product r w ∧ (∀ i < 8, z.regs (c.piWord i) = some (w i)) ∧
      ∀ a < c.base+126, z.regs a = s.regs a := by
  let e : Data scale :=
    ⟨Fixed.add 8 r 1, Nat.mod_lt _ (by decide), Fixed.word (Fixed.add 8 r 1),
      fun _ _ => Nat.mod_mod _ _⟩
  have h : Reads e s c.piInput := file.mpr inputs
  rw [checked,Bool.and_eq_true] at ok
  obtain ⟨z,path,hz,pc,out,keep⟩ :=
    verified (R := R) (M := M) (N := N) h.tracks safe line hc ok.1
  refine ⟨z,fun i => value e (.out 7 i),path,hz,pc,?_,file.mp out,?_⟩
  · exact fun i _ => acc_last_mod (n := 8) e.y i (x := piUp) (by decide) (by decide)
  · exact fun a ha => keep a (decide_eq_false (Nat.not_le_of_gt ha))

/-- The accumulators keep high halves which are deliberately read by later
columns. Each square reads only their low halves as input limbs. The
packing stage also reads limb 13 directly from the high half of limb 12. -/
def Site.Words (c : Site) (s : Thread) (y : ℕ) (packed : Prop := False) : Prop :=
  ∃ e : Data square, e.y = y ∧ (∀ i < 14, s.regs (c.limb i) = some (e.source i)) ∧
    (packed → e.source 12 < 2^64 ∧ e.source 12 / 2^32 = e.source 13)

theorem Site.Words.initial {r : ℕ} {w : ℕ → ℕ} (hw : Cutoff.Product r w)
    (h : ∀ i < 14, s.regs (c.limb i) = some (Cutoff.limb w i)) :
    c.Words s (Fixed.initial r) :=
  ⟨⟨Fixed.initial r, Cutoff.initial_lt r, Cutoff.limb w,
    fun _ hi => Cutoff.word_eq hw hi⟩,rfl,h,False.elim⟩

private theorem sqWord (e : Data square) {i : ℕ} (hi : i < 14) :
    value e (if i = 13 then .old 14 13 else .cell 13 (i+1)) % 2^32 =
      Fixed.word (Fixed.square e.y) i := by
  change _ = Fixed.word (Limbs.pack (fun j => Fixed.word (e.y*e.y) (14+j)) 14) i
  rw [Limbs.word_pack (w := fun j => Fixed.word (e.y*e.y) (14+j)) (fun _ _ => Nat.mod_lt _ (by decide)) hi]
  split
  · subst i
    change Fixed.word (z e.y e.y (13+1)) 13 % 2^32 = _
    rw [word_z_succ,partial_last _ (n := 14) e.bound]
    exact Nat.mod_mod _ _
  · have h := acc_last_mod (n := 14) e.y (i+1) e.bound (by decide)
    rw [show 14-1+(i+1) = 14+i by omega] at h
    exact h

theorem Site.square_run {y : ℕ} {packed : Prop} (ok : c.checked C = true)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.entryPc+489)
    (inputs : c.Words s y packed) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.entryPc+1337 ∧
      c.Words z (Fixed.square y) True ∧
      ∀ a, a < c.base+454 ∨ a = c.counter → z.regs a = s.regs a := by
  obtain ⟨e,rfl,regs,_⟩ := inputs
  have h : Reads e s c.sqInput := file.mpr regs
  rw [checked,Bool.and_eq_true] at ok
  obtain ⟨z,path,hz,pc,out,keep⟩ :=
    verified (R := R) (M := M) (N := N) h.tracks safe line hc ok.2
  have hb : Fixed.square e.y < 2^(32*square.n) := by
    rw [Fixed.square,Fixed.slice_eq]
    exact Nat.mod_lt _ (by decide)
  refine ⟨z,path,hz,pc,⟨⟨_,hb,_,fun _ hi => sqWord e hi⟩,rfl,file.mp out,?_⟩,?_⟩
  · exact fun _ => upper_eq e (a := .cell 13 13) (v := .old 14 13) rfl
  intro a ha
  apply keep
  exact decide_eq_false fun h => ha.elim (Nat.not_lt.mpr h.1) h.2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
