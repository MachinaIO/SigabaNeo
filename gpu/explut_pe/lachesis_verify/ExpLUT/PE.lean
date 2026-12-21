import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis Lachesis.Front

def macBody : Code := kernel% "../ptx/pe.ptx" "pe_mac"
def phaseBody : Code := kernel% "../ptx/pe.ptx" "pe_phase"

theorem pe_mac_trace (p x w pre acc q : Nat) : Refines macBody
    (params [p,x,w,pre,acc,q] ++ [output p (sum acc (shoup x w pre q) q)]) := by
  replay

theorem pe_phase_trace (p y z q : Nat) : Refines phaseBody
    (params [p,y,z,q] ++ [output p (diff y z q)]) := by
  replay

theorem pe_mac (p x w acc q : Nat) (hx : x < q) (hw : w < q) (ha : acc < q)
    (hq : 2*q < B) : Refines macBody
    (params [p,x,w,w*B/q,acc,q] ++ [output p ((acc + x*w)%q)]) := by
  have h := pe_mac_trace p x w (w*B/q) acc q
  rw [shoup_eq hx hw hq, sum_eq ha (Nat.mod_lt _ (by omega)) hq,
      Nat.add_mod_mod] at h
  exact h

theorem pe_phase (p y z q : Nat) (hy : y < q) (hz : z < q) (hq : 2*q < B) :
    Refines phaseBody (params [p,y,z,q] ++ [output p ((y+q-z)%q)]) := by
  rw [← diff_eq hy hz hq]
  exact pe_phase_trace p y z q

#print axioms pe_mac_trace
#print axioms pe_phase_trace
#print axioms pe_mac
#print axioms pe_phase
end ExpLUT
