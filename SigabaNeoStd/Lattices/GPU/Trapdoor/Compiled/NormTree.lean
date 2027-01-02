import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNorm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bridge

/-! # Register allocation and shuffle trees for the runtime Norm kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Warp SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem first (tid a b : Value) :
    Tree norm_kernel.body [(6,tid),(4,a),(7,b)] (pair 264 258 262)
      [pair 162 8 13,
       pair 185 167 171 (constants 151 152 154),
       pair 205 190 194 (constants 151 152 154),
       pair 225 213 217 (constants 151 152 154),
       pair 244 235 239 (constants 151 152 154)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a b : Value) :
    Tree norm_kernel.body [(266,tid),(4,a),(7,b)] (pair 348 274 275)
      [pair 286 277 278,
       pair 309 300 304 (constants 284 285 287),
       pair 328 322 326 (constants 284 285 287)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

def ports : Ports :=
  ⟨266,pair 162 8 13,pair 264 258 262,pair 286 277 278,pair 348 274 275,268,273,276,some 6⟩

theorem scatter (a b : UInt64) : Scatter norm_kernel.body ports [(4,a),(7,b)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _ _)
  test i _ hi := by
    have e := low32_ofNat (show i < 2^32 by omega)
    refine ⟨rfl,fun _ _ _ _ => ⟨?_,rfl,rfl,congrArg some e,rfl,rfl,trivial⟩⟩
    exact congrArg (fun v : UInt64 => some (if (low32 (v &&& 31)).toNat % 2^32 =
      (0:UInt64).toNat % 2^32 then 0 else 1 : UInt64)) e
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a b : UInt64) : Gather norm_kernel.body ports [(4,a),(7,b)] where
  source := rfl
  sink := rfl
  tree := path (second _ _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
