import SigabaNeoStd.Lattices.GPU.Run.Switching.Paths

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! Exact branch semantics of the conditional remainder. In particular,
the high-word test bounds both operands before either truncation. -/

variable {R : WriteSet} {M N : Mem} {ρ : SymRegs} {a : Site}
  {v q : UInt64} {d : ℕ} {C : List PInstr}

theorem remainder (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (h : Abs s a.test (beginRem a d v q ρ)) (nz : 0 < q.toNat)
    (siteOk : Shape C a d)
    (ok : Verified C a d (P.env t) R M N ρ v q (mag v % q)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z a.donePC (words a d v q (mag v % q) ρ) := by
  obtain ⟨lt,nTest,br,nWide,wideCode,jump,nSmall,narrowCode,nExt⟩ := siteOk
  obtain ⟨reg,skip,test,flag,big,bx,by',keep,small,sx,sy,ext⟩ := ok
  by_cases under : (mag v).toNat < q.toNat
  · rw [show bit ((mag v).toNat < q.toNat) = 1 from ite_eq_left under] at reg
    obtain ⟨z,g,hz⟩ := taken (R := R) (M := M) (N := N) h hc lt reg (by decide)
    have eq : mag v % q = mag v := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod,Nat.mod_eq_of_lt under]
    rw [eq];exact ⟨z,g,hz.sub skip.sub⟩
  rw [show bit ((mag v).toNat < q.toNat) = 0 from ite_eq_right under] at reg
  obtain ⟨j,f,hj⟩ := fall (R := R) (M := M) (N := N) h hc lt reg
  obtain ⟨k,e,hk⟩ := straight (R := R) (M := M) (N := N) hj hc hw
    a.checkSize [] (chooseRem a d v q ρ) nTest test
  by_cases low : ((mag v ||| q) &&& 18446744069414584320) = 0
  · rw [show smallTest v q = 1 from ite_eq_left low] at flag
    obtain ⟨hn,hd⟩ := (Grid.Index.high_mask _ _).mp low
    obtain ⟨b,g,hb⟩ := taken (R := R) (M := M) (N := N) hk hc br flag (by decide)
    obtain ⟨w,l,hw'⟩ := straight (R := R) (M := M) (N := N) hb hc hw
      (a.extra+2) [] (narrowRem a d v q ρ) nSmall small
    rw [(low_iff _).mpr hn] at sx
    rw [(low_iff _).mpr hd] at sy
    obtain ⟨u,r,hu⟩ := unsigned (R := R) (M := M) (N := N) hw' hc false 32
      a.narrowOut a.narrowNum a.narrowDen (mag v) q narrowCode sx sy hn hd nz
    obtain ⟨z,y,hz⟩ := straight (R := R) (M := M) (N := N) hu hc hw 1 []
      (words a d v q (low32 (mag v % q)) ρ) nExt ext
    rw [low_rem _ _ nz hd] at hz
    exact ⟨z,f.before (e.before (g.before (l.before (r.before y)))), hz⟩
  · rw [show smallTest v q = 0 from ite_eq_right low] at flag
    obtain ⟨b,g,hb⟩ := fall (R := R) (M := M) (N := N) hk hc br flag
    obtain ⟨w,l,hw'⟩ := straight (R := R) (M := M) (N := N) hb hc hw
      a.extra [] (bigRem a d v q ρ) nWide big
    obtain ⟨u,r,hu⟩ := unsigned (R := R) (M := M) (N := N) hw' hc false 64
      a.dest a.wideNum d (mag v) q wideCode bx by' (mag v).toNat_lt q.toNat_lt nz
    obtain ⟨z,y,hz⟩ := branch (R := R) (M := M) (N := N) hu hc jump rfl
    exact ⟨z,f.before (e.before (g.before (l.before (r.before y)))),hz.sub keep.sub⟩

def termAt (p : Param m) (x : Data) (t : GridId p) (r : ℕ) :=
  p.coeffView x (Tile.column.word (p.readBlock t.1) (pid t.2 r))

def remaining (p : Param m) (x : Data) (t : GridId p) (r : ℕ) :=
  mag (termAt p x t r) % p.q (p.col t.1)

def beginRegs (p : Param m) (x : Data) (L : Layout m) (t : GridId p) (r : ℕ) :=
  beginRem (site m r) (denom m) (termAt p x t r) (p.q (p.col t.1)) (frame p L t r)

def endRegs (p : Param m) (x : Data) (L : Layout m) (t : GridId p) (r : ℕ) :=
  words (site m r) (denom m) (termAt p x t r) (p.q (p.col t.1)) (remaining p x t r)
    (frame p L t r)

theorem residue (D : Device p P x L) (r : Fin 8)
    (hs : Abs s (site m r).test (beginRegs p x L t r)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (site m r).donePC (endRegs p x L t r) :=
  remainder (D.codeEq t) (D.window t) hs (p.q_pos (p.col_lt t.1))
    (shape m r) (verified p L t r _ _ _ _ _ _ _)

end Lift

end SigabaNeo.Lattices.GPU.Switching
