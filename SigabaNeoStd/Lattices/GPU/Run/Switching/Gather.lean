import SigabaNeoStd.Lattices.GPU.Run.Switching.Emit

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


theorem unrolled {M N : Mem} {R : WriteSet} {F : ℕ → WriteSet}
    {pc : ℕ → ℕ} {ρ : ℕ → SymRegs}
    (start : Abs s (pc 0) (ρ 0))
    (eachFree : ∀ i < 2048, ∀ l, F i l → ¬R l)
    (step : ∀ r : Fin 8, ∀ s, Abs s (pc r) (ρ r) →
      ∃ z, Lane P t R M N s z (F (pid t.2 r)) ∧ Abs z (pc (r.val+1)) (ρ (r.val+1))) :
    ∃ z, Lane P t R M N s z (written (eight F t.2)) ∧ Abs z (pc 8) (ρ 8) := by
  suffices go : ∀ n i : ℕ, i+n = 8 → ∀ w, Abs w (pc i) (ρ i) →
      ∃ z, Lane P t R M N w z (written ((eight F t.2).drop i)) ∧ Abs z (pc 8) (ρ 8) from
    go 8 0 rfl _ start
  intro n
  induction n with
  | zero =>
    intro i hi w h
    rw [Nat.add_zero] at hi
    subst i
    exact ⟨w,Lane.nil w,h⟩
  | succ n ih =>
    intro i hi w h
    have lim : i < 8 := by omega
    obtain ⟨u,f,g⟩ := step ⟨i,lim⟩ w h
    obtain ⟨z,k,hz⟩ := ih (i+1) (by omega) u g
    have hl : i < (eight F t.2).length := by simpa [eight] using lim
    have val : (eight F t.2)[i] = F (pid t.2 i) := by simp [eight]
    rw [List.drop_eq_getElem_cons hl,val]
    exact ⟨z,f.append k (eachFree _ (pid8_lt t.2 lim)),hz⟩

theorem gather {M N : Mem} (D : Device p P x L) (mem : Stable P M)
    (data : Contains .column 3 (p.readBlock t.1) (p.coeffView x) M)
    (out : holds "smem" .column t.1 (p.twisted x t.1) N)
    (hs : Abs s (before m 0) (startRegs p L t)) :
    ∃ z, Lane P t (readSet p t) M N s z (written (eight (cell "smem" .column t.1) t.2)) ∧
      Abs z (before m 8) (transformRegs p L t) := by
  refine unrolled (pc := before m) (ρ := progress p L t) (F := cell "smem" .column t.1) hs
    (fun _ _ _ h r => free r h.space) ?_
  intro r s hr
  rw [progress,ite_eq_left r.isLt] at hr
  obtain ⟨a,f,ha⟩ := fetch (t := t) (N := N) D mem data r hr
  obtain ⟨b,k,hb⟩ := residue (t := t) (R := readSet p t) (M := M) (N := N) D r ha
  obtain ⟨z,g,hz⟩ := emit (t := t) D mem out r hb
  exact ⟨z,f.before (k.before g),hz⟩

end Lift

end SigabaNeo.Lattices.GPU.Switching
