import SigabaNeoStd.Lattices.GPU.Run.Switching.Registers

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


namespace Up

open Coop
variable {e : ℕ} {p : Param (.up e)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.up e)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


private theorem flag (p : Param (.up e)) (t : GridId p) :
    (if (u (4*p.l)).toNat % 2^32 ≤ (u t.1).toNat % 2^32 then (1:UInt64) else 0) =
    (if 4*p.rows ≤ t.1.val then 1 else 0) := by
  have h : 4*p.l ≤ p.grid := p.bound.1
  have := p.small
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega : 4*p.l < 2^32),Nat.mod_eq_of_lt (by omega : t.1.val < 2^32)]
  rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Grid synchronization after phase 1. -/
def link1 (D : Device p P x L) :
    Link P false 859 875 (pre1 p L) (post1 p L) := by
  have site : Site (code (.up e)) 867 794 := by constructor <;> rfl
  refine Link.ofSite (ρ := keep1 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs m
    obtain ⟨u,init,hu⟩ := straight (R := blank) (M := m) (N := m) hs (D.codeEq t) (D.window t)
      1 [] (keep1 p L t) rfl ⟨congrArg some (follower_eq t),by live⟩
    have more : MoveTo P t (target 867 794 (keep1 p L) t) u := by
      refine elect (pred := 788) hu (D.codeEq t) rfl rfl (by live) ?_
      intro a ha v
      exact straight ha (D.codeEq t) (D.window t) 5 [] (Site.arrive 794 t.1 (keep1 p L t))
        rfl ⟨congrArg some (increment p.small t.1),by live⟩
    obtain ⟨z,send,hz⟩ := more m
    exact ⟨z,init.before send,hz⟩
  · intro t s hs m
    exact straight hs (D.codeEq t) (D.window t) 1 [] (post1 p L t) rfl
      ⟨congrArg some (flag p t),by live⟩

/-- Grid synchronization after phase 2. -/
def link2 (D : Device p P x L) :
    Link P true 1904 1919 (pre2 p L) (post2 p L) := by
  have site : Site (code (.up e)) 1911 1762 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre2 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 788) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 5 [] (Site.arrive 1762 t.1 (pre2 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs m
    exact straight hs (D.codeEq t) (D.window t) 1 [] (post2 p L t) rfl
      ⟨congrArg some (low32_ofNat (by have := p.cols_le;change e < 2^30 at this;omega : e < 2^32)),by live⟩

/-- Grid synchronization after phase 3. -/
def link3 (D : Device p P x L) :
    Link P false 3164 3179 (pre3 p L) (post3 p L) := by
  have site : Site (code (.up e)) 3172 2907 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre3 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 788) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 6 [] (Site.arrive 2907 t.1 (pre3 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs
    exact already hs

/-- Grid synchronization after phase 4. -/
def link4 (D : Device p P x L) :
    Link P true 4054 4069 (pre4 p L) (doneRegs p) := by
  have site : Site (code (.up e)) 4062 3705 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre4 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 788) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 6 [] (Site.arrive 3705 t.1 (pre4 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs
    exact already (hs.sub (ρ' := []) (by intro r v hv;cases hv))

end Up

end SigabaNeo.Lattices.GPU.Switching
