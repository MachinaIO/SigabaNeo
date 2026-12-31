import SigabaNeoStd.GPU.PTX.Block.SharedPair
import SigabaNeoStd.Lattices.GPU.Run.Switching.Cells

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The first DIT stage and last DIF stage use an aligned ld.v2.b64.
DIT writes the pair with st.v2.b64. DIF writes its two halves separately. -/

def adjacent (sym : String) (c i : ℕ) (l : Loc) := cell sym .line c (2*i) l ∨ cell sym .line c (2*i+1) l

variable {sym : String} {c i : ℕ} {m : Mem}
  {R : Loc → Prop} {e : Env Reg Loc} {v : Values}

theorem holds.read2 (h : holds sym .line c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 1024) (allow : ∀ l, adjacent sym c i l → R l) :
    ReadVector e R m (.sp .shared) 8 (addressOf .line (2*i)) [v (2*i),v (2*i+1)] :=
  Shared.holds.read2 (n := 2048) h arr (by omega) (by omega) allow

theorem holds.write2 (h : holds sym .line c v m) (arr : Shared e sym c 1024 16896)
    (hi : i < 1024) :
    WriteVector e m (.sp .shared) 8 (addressOf .line (2*i)) [v (2*i),v (2*i+1)] (adjacent sym c i) :=
  Shared.holds.write2 (n := 2048) h arr (by omega) (by omega)

theorem Pass.first (i k : ℕ) : Pass.s1.place i k = 2*i+k := by
  simp [Pass.place,Pass.half,Nat.mod_one]

end SigabaNeo.Lattices.GPU.Switching
