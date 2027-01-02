import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffEnter

/-!
# Mask test and six-word output of the compiled cutoff
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

private def upper (x : ℕ → ℕ) :=
  cells 7 (fun j => (⟨0,0⟩ : Site).limb (7+j)) (fun j => x (7+j))

private def test (x bucket : ℕ) :=
  (AluOp.setp .ne 64 true).apply
    [(AluOp.and 64).apply
      [(AluOp.shr 64 false).apply [18446744069414584320,join bucket],x],0]

private def field (x : ℕ → ℕ) (i : ℕ) :=
  if i = 12 then x i else (AluOp.and 64).apply [x i,4294967295]

private def extract (x : ℕ → ℕ) (bucket i : ℕ) :=
  let pair := if i = 5 then x 12 else
    (AluOp.bfi 64).apply [field x (i+8),field x (i+7),32,32]
  (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply
    [pair,(AluOp.sub 32).apply [32,join bucket]]]

private theorem test_steps (x : ℕ → ℕ) (bucket : ℕ) :
    Segment 1340 14 (bytes 32 bucket ++ upper x)
      ((1323,test (x 13) bucket)::(upper x ++ returned (fun _ => 2^32-1))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem field_steps (x : ℕ → ℕ) (bucket : ℕ) :
    Segment 1355 28 (bytes 32 bucket ++ upper x) (returned (extract x bucket)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem extract_eq (d : Mac.Data Mac.square) {bucket i : ℕ} (hk : bucket ≤ 31)
    (pair : d.source 12 < 2^64 ∧ d.source 12 / 2^32 = d.source 13) (hi : i < 6) :
    extract d.source bucket i = window d.y bucket i := by
  have hw (i : ℕ) (h : i < 14) : field d.source i % 2^32 = Fixed.word d.y i := by
    unfold field
    split
    · exact d.low i h
    · rw [low_apply,Nat.mod_mod];exact d.low i h
  unfold extract
  dsimp only
  rw [join_eq (by omega : bucket < 2^32)]
  split
  next h =>
    subst i
    have hh : d.source 13 < 2^32 := by omega
    have eq := d.low 13 (by decide)
    rw [Nat.mod_eq_of_lt hh] at eq
    exact top_count_apply (by omega) pair.1 (pair.2.trans eq) (d.low _ (by decide))
  · exact pair_count_apply (by omega) (hw _ (by omega)) (hw _ (by omega))

theorem pack_run {b bucket : ℕ} (code : Regions c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.entryPc+1340)
    (words : c.Words s b True) (hk : bucket ≤ 31)
    (key : Known s c.base (bytes 32 bucket)) :
    ∃ z, Lane P t R M N s z blank ∧ Ready c z 1383 (returned (Fixed.word (Fixed.pack b bucket))) ∧
      Keep c s z := by
  obtain ⟨d,rfl,regs,pair⟩ := words
  specialize pair trivial
  have upperIn : Known s c.base (upper d.source) := by
    rw [upper,known_cells]
    intro j hj
    simpa [Mac.Site.limb] using regs (7+j) (by omega)
  have flag : test (d.source 13) bucket = if overflow d.y bucket then 1 else 0 := by
    have hh : d.source 13 < 2^32 := by omega
    have eq := d.low 13 (by decide)
    rw [Nat.mod_eq_of_lt hh] at eq
    rw [test,join_eq (by omega : bucket < 2^32),eq,overflow_apply _ hk]
  obtain ⟨a,path,⟨sa,pc,out⟩,keep⟩ := code.overflow.run (R := R) (M := M) (N := N)
    hc (test_steps d.source bucket) ⟨safe,line,known_append.mpr ⟨key,upperIn⟩⟩
  rw [flag] at pc
  rw [known_append] at out
  by_cases h : overflow d.y bucket
  · rw [ite_eq_left h] at pc
    refine ⟨a,path,⟨sa,pc,?_⟩,keep⟩
    rw [returned,known_cells]
    have hw := out.2
    rw [returned,known_cells] at hw
    intro i hi
    rw [word_pack _ _ hi,packWord_of_overflow h]
    exact hw i hi
  · rw [ite_eq_right h] at pc
    obtain ⟨z,last,⟨sz,loc,hz⟩,frame⟩ := code.pack.run (R := R) (M := M) (N := N)
      hc (field_steps d.source bucket) ⟨sa,pc,known_append.mpr ⟨keep.bucket key,out.1⟩⟩
    refine ⟨z,path.before last,⟨sz,loc,?_⟩,keep.trans frame⟩
    rw [returned,known_cells] at hz ⊢
    intro i hi
    rw [hz i hi,extract_eq d hk pair hi,word_pack _ _ hi,packWord_of_not_overflow h]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
