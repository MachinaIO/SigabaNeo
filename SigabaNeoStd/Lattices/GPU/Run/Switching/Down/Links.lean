import SigabaNeoStd.Lattices.GPU.Run.Switching.Registers

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


namespace Down

open Coop
variable {add : Bool} {p : Param (.down add)} {P : Machine (GridId p)} {x : Data}
  {L : Layout (.down add)} {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


private theorem flag (p : Param (.down add)) (t : GridId p) :
    (if (7:UInt64).toNat % 2^32 < (u t.1).toNat % 2^32 then (1:UInt64) else 0) =
    (if 4*p.rows ≤ t.1.val then 1 else 0) := by
  have := p.small
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : t.1.val < 2^32)]
  rfl

private theorem lastFlag (p : Param (.down add)) (t : GridId p) :
    (if (1:UInt64).toNat % 2^32 < (u (p.row t.1)).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
  have h : p.row t.1 < 2 := p.row_lt t.1
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : p.row t.1 < 2^32)]
  exact ite_eq_right (by change ¬1 < p.row _;omega)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Grid synchronization after phase 1. -/
def link1 (D : Device p P x L) :
    Link P false 808 824 (pre1 p L) (post1 p L) := by
  have site : Site (code (.down add)) 816 743 := by constructor <;> rfl
  refine Link.ofSite (ρ := keep1 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs m
    obtain ⟨u,init,hu⟩ := straight (R := blank) (M := m) (N := m) hs (D.codeEq t) (D.window t)
      1 [] (keep1 p L t) rfl ⟨congrArg some (follower_eq t),by live⟩
    have more : MoveTo P t (target 816 743 (keep1 p L) t) u := by
      refine elect (pred := 737) hu (D.codeEq t) rfl rfl (by live) ?_
      intro a ha v
      exact straight ha (D.codeEq t) (D.window t) 5 [] (Site.arrive 743 t.1 (keep1 p L t))
        rfl ⟨congrArg some (increment p.small t.1),by live⟩
    obtain ⟨z,send,hz⟩ := more m
    exact ⟨z,init.before send,hz⟩
  · intro t s hs m
    exact straight hs (D.codeEq t) (D.window t) 1 [] (post1 p L t) rfl
      ⟨congrArg some (flag p t),by live⟩

/-- Grid synchronization after phase 2. -/
def link2 (D : Device p P x L) :
    Link P true 1912 1926 (pre2 p L) (post2 p L) := by
  have site : Site (code (.down add)) 1919 1770 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre2 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 737) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 5 [] (Site.arrive 1770 t.1 (pre2 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs
    exact already hs

/-- Grid synchronization after phase 3. -/
def link3 (D : Device p P x L) :
    Link P false 3201 3217 (pre3 p L) (post3 p L) := by
  have site : Site (code (.down add)) 3209 2944 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre3 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 2937) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 6 [] (Site.arrive 2944 t.1 (pre3 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs m
    exact straight hs (D.codeEq t) (D.window t) 1 [] (post3 p L t) rfl
      ⟨congrArg some (lastFlag p t),by live⟩

/-- Grid synchronization after phase 4. -/
def link4 (D : Device p P x L) :
    Link P true 4378 4393 (pre4 p L) (doneRegs p) := by
  have site : Site (code (.down add)) 4386 4028 := by constructor <;> rfl
  refine Link.ofSite (ρ := pre4 p L) site _ D.codeEq rfl rfl
    (fun _ => rfl) (u L.statusAddr) (fun _ => rfl) (fun c => (D.heap (c,0)).counter) ?_ ?_
  · intro t s hs
    refine elect (pred := 4021) hs (D.codeEq t) rfl rfl (by live) ?_
    intro a ha v
    exact straight ha (D.codeEq t) (D.window t) 6 [] (Site.arrive 4028 t.1 (pre4 p L t))
      rfl ⟨congrArg some (increment p.small t.1),by live⟩
  · intro t s hs
    exact already (hs.sub (ρ' := []) (by intro r v hv;cases hv))

end Down

end SigabaNeo.Lattices.GPU.Switching
