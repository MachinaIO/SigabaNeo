import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardBodySteps

/-!
# The second layer of the body of `ntt_forward_kernel`

Instructions 413..462 apply the butterflies of half 0 to the lanes 0, 1 and 2, 3
of the registers that hold the first layer. Their only loads read the two tables.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {T : Type} {P : Machine T} {t : T} {M N : Mem}
  {c g s : ℕ} {ρ : SymRegs} {tab : Table p} {x y z : ℕ → ZMod p}

variable (hc : (P.env t).code = ntt_forward_kernel.body) (hw : (P.env t).window = 0)
  (arr : Tile (P.env t) c) (hρ : ∀ r ∈ ρ, r.1 < 246)

include hc hw arr hρ in
/-- 413..437: the butterfly of the lanes 0 and 1. -/
theorem cross (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hz : z = tab.layer true s y) :
    Go P t (reads c s g) M N 413 (midRegs s g p y ++ ρ) 438
      (((379,word s g z 1)::crossLow s g p tab y z) ++ ρ) := by
  have low := lower_used.1
  have f : plus (word s g y 1) (word s g y 0) (u p) = word s g z 0 ∧
      times (gap s g y 0 1) (power s g tab 0 0) (shoup s g tab 0 0) (u p) = word s g z 1 := by
    rw [hz]
    exact forward_pair tab hs (.inl rfl) hg (by decide) low y
  have tb : Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1024+turn s g 0 0))
        (power s g tab 0 0).toNat ∧
      Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1536+turn s g 0 0))
        (shoup s g tab 0 0).toNat := m.table arr hs (.inl rfl) (by decide) low
  have e356 : twiddleWord (u (lane s g 0)) (u (2^(s+1)-1)) (u (10-(s+1))) = turnWord s g 0 0 :=
    twiddleWord_zero hs (Ownership.position_lt hs hg (by decide))
  have e367 : tableWord (u 1024) (twiddleWord (u (lane s g 0)) (u (2^(s+1)-1)) (u (10-(s+1))))
      (u 1024) = powerAt s g 0 0 := by
    rw [e356]
    exact tableWord_twiddle hs (.inl rfl) (by decide) low
  have e370 : tableWord (u 1024) (twiddleWord (u (lane s g 0)) (u (2^(s+1)-1)) (u (10-(s+1))))
      (u 1536) = shoupAt s g 0 0 := by
    rw [e356]
    exact tableWord_shoup hs (.inl rfl) (by decide) low
  exact
    (Go.alu hc hw 16 (pc := 413) (midRegs s g p y) (crossRegs s g p y z) hρ rfl rfl rfl
      ⟨congrArg some e356,congrArg some f.1,rfl,congrArg some e367,congrArg some e370,
        by live⟩).seq
    ((load hc hw (pc := 429) (i := 1024+turn s g 0 0) (v := power s g tab 0 0) rfl rfl
      tb.1).seq
    ((Go.alu hc hw 1 (pc := 430) ((371,power s g tab 0 0)::crossRegs s g p y z)
      (crossLow s g p tab y z) hρ rfl rfl rfl (by live)).seq
    ((load hc hw (pc := 431) (i := 1536+turn s g 0 0) (v := shoup s g tab 0 0) rfl rfl
      tb.2).seq
    (Go.alu hc hw 6 (pc := 432) ((373,shoup s g tab 0 0)::crossLow s g p tab y z)
      ((379,word s g z 1)::crossLow s g p tab y z) hρ rfl rfl rfl
      ⟨congrArg some f.2,by live⟩))))

include hc hw arr hρ in
/-- 438..462: the butterfly of the lanes 2 and 3. -/
theorem final (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hz : z = tab.layer true s y) :
    Go P t (reads c s g) M N 438 (((379,word s g z 1)::crossLow s g p tab y z) ++ ρ) 463
      (outRegs s g p z ++ ρ) := by
  have low := lower_used.2.1
  have f : plus (word s g y 3) (word s g y 2) (u p) = word s g z 2 ∧
      times (gap s g y 2 3) (power s g tab 0 2) (shoup s g tab 0 2) (u p) = word s g z 3 := by
    rw [hz]
    exact forward_pair tab hs (.inl rfl) hg (by decide) low y
  have tb : Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1024+turn s g 0 2))
        (power s g tab 0 2).toNat ∧
      Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1536+turn s g 0 2))
        (shoup s g tab 0 2).toNat := m.table arr hs (.inl rfl) (by decide) low
  have e381 : twiddleWord (u (lane s g 2)) (u (2^(s+1)-1)) (u (10-(s+1))) = turnWord s g 0 2 :=
    twiddleWord_zero hs (Ownership.position_lt hs hg (by decide))
  have e392 : tableWord (u 1024) (twiddleWord (u (lane s g 2)) (u (2^(s+1)-1)) (u (10-(s+1))))
      (u 1024) = powerAt s g 0 2 := by
    rw [e381]
    exact tableWord_twiddle hs (.inl rfl) (by decide) low
  have e395 : tableWord (u 1024) (twiddleWord (u (lane s g 2)) (u (2^(s+1)-1)) (u (10-(s+1))))
      (u 1536) = shoupAt s g 0 2 := by
    rw [e381]
    exact tableWord_shoup hs (.inl rfl) (by decide) low
  exact
    (Go.alu hc hw 16 (pc := 438) ((379,word s g z 1)::crossLow s g p tab y z)
      (lastRegs s g p tab y z) hρ rfl rfl rfl
      ⟨rfl,congrArg some e381,congrArg some f.1,rfl,congrArg some e392,congrArg some e395,
        by live⟩).seq
    ((load hc hw (pc := 454) (i := 1024+turn s g 0 2) (v := power s g tab 0 2) rfl rfl
      tb.1).seq
    ((Go.alu hc hw 1 (pc := 455) ((396,power s g tab 0 2)::lastRegs s g p tab y z)
      (lastLow s g p tab y z) hρ rfl rfl rfl (by live)).seq
    ((load hc hw (pc := 456) (i := 1536+turn s g 0 2) (v := shoup s g tab 0 2) rfl rfl
      tb.2).seq
    (Go.alu hc hw 6 (pc := 457) ((398,shoup s g tab 0 2)::lastLow s g p tab y z)
      (outRegs s g p z) hρ rfl rfl rfl ⟨congrArg some f.2,by live⟩))))

include hc hw arr hρ in
/-- 413..462: the four words of the group after the layer of half 0. -/
theorem second (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hz : z = tab.layer true s y) :
    Go P t (reads c s g) M N 413 (midRegs s g p y ++ ρ) 463 (outRegs s g p z ++ ρ) :=
  (cross hc hw arr hρ hs hg m hz).seq (final hc hw arr hρ hs hg m hz)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
