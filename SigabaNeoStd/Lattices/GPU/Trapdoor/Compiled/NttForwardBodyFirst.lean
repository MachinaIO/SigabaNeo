import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardBodySteps

/-!
# Addresses and the first layer of the body of `ntt_forward_kernel`

Instructions 345..412 compute the four shared addresses of group `g`, load its
four words and apply the butterflies of half 1 to the lanes 0, 2 and 1, 3.
Every load reads the tile before the pass. The registers of the caller survive.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {T : Type} {P : Machine T} {t : T} {M N : Mem}
  {c g s : ℕ} {ρ : SymRegs} {tab : Table p} {x y : ℕ → ZMod p}

section address

variable (hc : (P.env t).code = ntt_forward_kernel.body) (hw : (P.env t).window = 0)
  (hρ : ∀ r ∈ ρ, r.1 < 246)

local notation "β" => baseWord (u g) (u s) (u (s+2)) (u (2^s-1))

omit [Fact p.Prime] in
include hc hw hρ in
/-- 345..360: the base of the group, its positions and its shared addresses. -/
theorem address {R : WriteSet} (hs : Ownership.Pass s) (hg : g < 256) :
    Go P t R M N 345 (atBody s g p ρ) 361 (addressRegs s g p ++ ρ) := by
  have base : β = u (Ownership.base s g) := baseWord_eq hs hg
  have e290 : β = u (lane s g 0) := by
    rw [base,lane,Ownership.position,Nat.zero_mul,Nat.add_zero]
  have e292 : slotWord (u 1024) β = place s g 0 := by
    rw [base,slotWord_base hs hg]
    rfl
  have e293 : laneWord (u (1*2^s)) β = u (lane s g 1) := by
    rw [base,laneWord_eq hs hg (by decide)]
    rfl
  have e295 : slotWord (slotWord (u 1024) β) (u (1*2^s)) = place s g 1 := by
    rw [base,slotWord_position hs hg (by decide)]
    rfl
  have e296 : laneWord (u (2*2^s)) β = u (lane s g 2) := by
    rw [base,laneWord_eq hs hg (by decide)]
    rfl
  have e298 : slotWord (slotWord (u 1024) β) (u (2*2^s)) = place s g 2 := by
    rw [base,slotWord_position hs hg (by decide)]
    rfl
  have e300 : slotWord (slotWord (u 1024) β) (u (3*2^s)) = place s g 3 := by
    rw [base,slotWord_position hs hg (by decide)]
    rfl
  have e302 : twiddleWord β (u (2^(s+2)-1)) (u (10-(s+2))) = turnWord s g 1 0 := by
    rw [e290]
    exact twiddleWord_one hs (Ownership.position_lt hs hg (by decide))
  exact Go.alu hc hw 16 (pc := 345) (bodyRegs s g p) (addressRegs s g p) hρ rfl rfl rfl
    ⟨congrArg some e290,congrArg some e292,congrArg some e293,congrArg some e295,
      congrArg some e296,congrArg some e298,congrArg some e300,congrArg some e302,by live⟩

end address

section layer

variable (hc : (P.env t).code = ntt_forward_kernel.body) (hw : (P.env t).window = 0)
  (arr : Tile (P.env t) c) (hρ : ∀ r ∈ ρ, r.1 < 246)

include hc hw arr hρ in
/-- 361..387: the butterfly of the lanes 0 and 2. -/
theorem pair (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hy : y = tab.layer true (s+1) x) :
    Go P t (reads c s g) M N 361 (addressRegs s g p ++ ρ) 388
      (pairRegs s g p tab x y ++ ρ) := by
  have low := lower_used.2.2.1
  have f : plus (word s g x 2) (word s g x 0) (u p) = word s g y 0 ∧
      times (gap s g x 0 2) (power s g tab 1 0) (shoup s g tab 1 0) (u p) = word s g y 2 := by
    rw [hy]
    exact forward_pair tab hs (.inr rfl) hg (by decide) low x
  have tb : Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1024+turn s g 1 0))
        (power s g tab 1 0).toNat ∧
      Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1536+turn s g 1 0))
        (shoup s g tab 1 0).toNat := m.table arr hs (.inr rfl) (by decide) low
  have e315 : tableWord (u 1024) (turnWord s g 1 0) (u 1024) = powerAt s g 1 0 :=
    tableWord_twiddle hs (.inr rfl) (by decide) low
  have e318 : tableWord (u 1024) (turnWord s g 1 0) (u 1536) = shoupAt s g 1 0 :=
    tableWord_shoup hs (.inr rfl) (by decide) low
  have e329 : twiddleWord (u (lane s g 1)) (u (2^(s+2)-1)) (u (10-(s+2))) = turnWord s g 1 1 :=
    twiddleWord_one hs (Ownership.position_lt hs hg (by decide))
  exact
    (load hc hw (pc := 361) (σ := addressRegs s g p ++ ρ) (i := lane s g 2)
      (v := word s g x 2) rfl rfl (m.load arr hs hg (by decide))).seq
    ((load hc hw (pc := 362) (i := lane s g 0) (v := word s g x 0) rfl rfl
      (m.load arr hs hg (by decide))).seq
    ((Go.alu hc hw 14 (pc := 363) ((304,word s g x 0)::(303,word s g x 2)::addressRegs s g p)
      (sumRegs s g p x y) hρ rfl rfl rfl
      ⟨congrArg some f.1,rfl,congrArg some e315,congrArg some e318,by live⟩).seq
    ((load hc hw (pc := 377) (i := 1024+turn s g 1 0) (v := power s g tab 1 0) rfl rfl
      tb.1).seq
    ((Go.alu hc hw 1 (pc := 378) ((319,power s g tab 1 0)::sumRegs s g p x y)
      (lowRegs s g p tab x y) hρ rfl rfl rfl (by live)).seq
    ((load hc hw (pc := 379) (i := 1536+turn s g 1 0) (v := shoup s g tab 1 0) rfl rfl
      tb.2).seq
    (Go.alu hc hw 8 (pc := 380) ((321,shoup s g tab 1 0)::lowRegs s g p tab x y)
      (pairRegs s g p tab x y) hρ rfl rfl rfl
      ⟨congrArg some f.2,congrArg some e329,by live⟩))))))

include hc hw arr hρ in
/-- 388..412: the butterfly of the lanes 1 and 3. -/
theorem partner (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hy : y = tab.layer true (s+1) x) :
    Go P t (reads c s g) M N 388 (pairRegs s g p tab x y ++ ρ) 413
      (midRegs s g p y ++ ρ) := by
  have low := lower_used.2.2.2
  have f : plus (word s g x 3) (word s g x 1) (u p) = word s g y 1 ∧
      times (gap s g x 1 3) (power s g tab 1 1) (shoup s g tab 1 1) (u p) = word s g y 3 := by
    rw [hy]
    exact forward_pair tab hs (.inr rfl) hg (by decide) low x
  have tb : Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1024+turn s g 1 1))
        (power s g tab 1 1).toNat ∧
      Load (P.env t) (reads c s g) M (.sp .shared) 4 (atSlot (1536+turn s g 1 1))
        (shoup s g tab 1 1).toNat := m.table arr hs (.inr rfl) (by decide) low
  have e342 : tableWord (u 1024) (turnWord s g 1 1) (u 1024) = powerAt s g 1 1 :=
    tableWord_twiddle hs (.inr rfl) (by decide) low
  have e345 : tableWord (u 1024) (turnWord s g 1 1) (u 1536) = shoupAt s g 1 1 :=
    tableWord_shoup hs (.inr rfl) (by decide) low
  exact
    (load hc hw (pc := 388) (σ := pairRegs s g p tab x y ++ ρ) (i := lane s g 3)
      (v := word s g x 3) rfl rfl (m.load arr hs hg (by decide))).seq
    ((load hc hw (pc := 389) (i := lane s g 1) (v := word s g x 1) rfl rfl
      (m.load arr hs hg (by decide))).seq
    ((Go.alu hc hw 14 (pc := 390)
      ((331,word s g x 1)::(330,word s g x 3)::pairRegs s g p tab x y)
      (nextRegs s g p tab x y) hρ rfl rfl rfl
      ⟨congrArg some f.1,rfl,congrArg some e342,congrArg some e345,by live⟩).seq
    ((load hc hw (pc := 404) (i := 1024+turn s g 1 1) (v := power s g tab 1 1) rfl rfl
      tb.1).seq
    ((Go.alu hc hw 1 (pc := 405) ((346,power s g tab 1 1)::nextRegs s g p tab x y)
      (secondRegs s g p tab x y) hρ rfl rfl rfl (by live)).seq
    ((load hc hw (pc := 406) (i := 1536+turn s g 1 1) (v := shoup s g tab 1 1) rfl rfl
      tb.2).seq
    (Go.alu hc hw 6 (pc := 407) ((348,shoup s g tab 1 1)::secondRegs s g p tab x y)
      (midRegs s g p y) hρ rfl rfl rfl ⟨congrArg some f.2,by live⟩))))))

include hc hw arr hρ in
/-- 345..412: the four words of the group after the layer of half 1. -/
theorem first (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab true c x M)
    (hy : y = tab.layer true (s+1) x) :
    Go P t (reads c s g) M N 345 (atBody s g p ρ) 413 (midRegs s g p y ++ ρ) :=
  (address hc hw hρ hs hg).seq
    ((pair hc hw arr hρ hs hg m hy).seq (partner hc hw arr hρ hs hg m hy))

end layer

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
