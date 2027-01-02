import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments

/-! # The aligned status address shared by the proposal kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def flagAddress (s : Shape) (draw : ℕ) :=
  let a := (((extend s.count+extend s.dim)%2^64)*extend s.n)%2^64
  let b := Digits.aligned (((a <<< 3)%2^64+15)%2^64)
  ((((wide s.width s.n <<< 4)%2^64+draw)%2^64+b)%2^64)

theorem flag_eq {s : Shape} {draw : ℕ} (h : s.Valid) (lt : draw+s.drawStatus < 2^64) :
    flagAddress s draw = draw+s.drawStatus := by
  have hc : s.count < 2^32 := by have := h.towers; omega
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have hw : s.width < 2^32 := by have := h.width_le; omega
  simp only [flagAddress]
  rw [extend_eq hc,extend_eq h.dim,wide_eq hw hn,Nat.shiftLeft_eq,
    show s.width*s.n*2^4 = 16*s.cells by unfold cells; omega]
  have h0 : 16*s.cells+draw < 2^64 := by unfold drawStatus at lt; omega
  rw [Nat.mod_eq_of_lt (show 16*s.cells < 2^64 by omega),Nat.mod_eq_of_lt h0,
    Nat.add_comm (16*s.cells+draw)]
  have fit : 16*s.cells+draw+s.v < 2^64 := by unfold drawStatus at lt; omega
  calc
    _ = 16*s.cells+draw+s.v := Digits.imageBase_eq h fit
    _ = draw+s.drawStatus := by unfold drawStatus; omega


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
