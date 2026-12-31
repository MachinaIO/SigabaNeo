import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformScan

/-!
# Returning to the common store from either branch of the reader

Every rejected window executes one atomic maximum on the key status.
Its result register is dead, but the memory update is observable.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {s z : Thread} {ρ σ τ : SymRegs} {pc yes no next pc' n k q r p : ℕ}
  {C : List PInstr} {w : Word} {H : Thread → Prop}
  {d b off target : ℕ} {addr : UInt64} {v : Words64 k}

def Arrives (P : Machine T) (t : T) (w : Word) (R : WriteSet) (M N : Mem)
    (pc : ℕ) (ρ : SymRegs) (next : ℕ) (σ : SymRegs) (W : WriteSet) (b : ℕ) :=
  ∀ s, Abs s pc ρ → Path P t w R M N (fun z => Abs z next σ) s W b

theorem Arrives.seq {W' : WriteSet} (left : Arrives P t w R M N pc ρ next σ W b)
    (right : Arrives P t w R M N next σ pc' τ W' n) :
    Arrives P t w R M N pc ρ pc' τ (fun l => W l ∨ W' l) (max b n) :=
  fun _ h => (left _ h).bind right

theorem Arrives.stores (left : Arrives P t w R M N pc ρ next σ blank b)
    (right : ∀ u, Abs u next σ → ∃ z, Lane P t R M N u z W ∧ Abs z pc' τ) :
    Arrives P t w R M N pc ρ pc' τ W b := by
  intro s h
  rw [← Nat.max_zero b]
  refine (left s h).thenDo ?_
  intro u hu
  obtain ⟨z,run,hz⟩ := right u hu
  exact .plain run hz

theorem Jump.before {W : WriteSet} (head : Jump P t R M N pc ρ next σ)
    (nextRun : Arrives P t w R M N next σ pc' τ W b) :
    Arrives P t w R M N pc ρ pc' τ W b :=
  fun _ hs => head.thenPath nextRun hs

theorem Jump.attach (head : Jump P t R M N pc ρ next σ)
    (rest : Jump P t R M N next σ pc' τ) : Jump P t R M N pc ρ pc' τ := by
  intro s hs
  obtain ⟨u,hu,hu'⟩ := head s hs
  obtain ⟨z,hz,hz'⟩ := rest u hu'
  exact ⟨z,hu.before hz,hz'⟩

theorem report (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (size : w.n = 4) (ptr : (P.env t).bytes (.sp .global) 4 4 addr.toNat = some w.locs)
    (p d : ℕ)
    (len : ((C.drop pc).take 1).length = 1)
    (firstStep : check (P.env t) R M N ((C.drop pc).take 1) ρ [] []
      (fun σ => Live σ ((p,addr)::ρ)))
    (atMax : C[pc+1]? = some (none,w.instr d (.disp p 64 0) (.imm 1)))
    (move : ((C.drop (pc+2)).take 1).length = 1)
    (clear : ∀ old, check (P.env t) R M N ((C.drop (pc+2)).take 1)
      ((d,old)::(p,addr)::ρ) [] [] (fun σ => Live σ ((r,0)::τ)))
    (jump : C[pc+3]? = some (none,.bra target)) :
    Arrives P t w R M N pc ρ target ((r,0)::τ) blank 1 := by
  intro s hs
  obtain ⟨u,first,hu⟩ := straight hs hc hw 1 [] ((p,addr)::ρ) len firstStep
  refine .before first (Path.update (a := 1) (v := 0) (dest := d)
    (ptr := .disp p 64 0) (src := .imm 1) (i := addr.toNat) hu.1 ?_ ?_ rfl ?_ ?_ ?_)
  · rw [hc,hu.2.1,atMax]
  · exact src_ok hu hw (x := addr) (by simp [PtxSym.Block.src,symSrc,look,off])
  · rw [size]; decide
  · rw [size]; exact ptr
  · intro old
    have bound : old.val < 2^64 := lt_trans old.isLt (by rw [size]; decide)
    have set := hu.set d (UInt64.ofNat old.val)
    rw [toNat_ofNat_lt bound] at set
    obtain ⟨v,second,hv⟩ := straight set hc hw 1 [] ((r,0)::τ) move (clear _)
    obtain ⟨z,last,hz⟩ := Jump.skip (R := R) (M := M) (N := N) (ρ := (r,0)::τ) hc jump v hv
    exact .plain (second.before last) hz

theorem Scan.finish [NeZero q]
    (scan : Scan P t R M N ρ pc yes no r q v)
    (success : ∀ x, Jump P t R M N yes ((r,coin x)::ρ) target
      ((d,u (Fin.ofNat q x.val).val)::τ))
    (failure : Arrives P t w R M N no ρ target ((d,0)::τ) blank 1) :
    Arrives P t w R M N pc ρ target ((d,u (result (Layout.uniform q k v)).val)::τ) blank
      (missing (Layout.uniform q k v)) := by
  rw [← accepted_eq]
  unfold Scan at scan
  cases h : accepted q k v with
  | none =>
    rw [h] at scan
    exact Jump.before scan failure
  | some x =>
    rw [h] at scan
    intro s hs
    obtain ⟨z,lane,hz⟩ := Jump.attach scan (success x) s hs
    exact .plain lane hz

theorem straightLine (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (len : ((C.drop pc).take n).length = n)
    (ok : check (P.env t) R M N ((C.drop pc).take n) ρ [] [] (fun σ => Live σ τ)) :
    Jump P t R M N pc ρ (pc+n) τ :=
  fun _ hs => straight hs hc hw n [] τ len ok

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
