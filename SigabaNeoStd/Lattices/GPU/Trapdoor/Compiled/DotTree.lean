import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bridge

/-! # Register allocation and shuffle trees for the runtime Dot kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Warp SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem first (tid a b c d : Value) :
    Tree dot_kernel.body [(11,tid),(6,a),(8,b),(14,c),(32,d)] (pair 169 175 179)
      [pair 67 38 39,
       pair 90 83 88 (constants 67 68 70),
       pair 110 107 111 (constants 67 68 70),
       pair 130 130 134 (constants 67 68 70),
       pair 149 152 156 (constants 67 68 70)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a b c d : Value) :
    Tree dot_kernel.body [(11,tid),(6,a),(8,b),(14,c),(32,d)] (pair 252 190 191)
      [pair 190 193 194,
       pair 213 216 220 (constants 200 201 203),
       pair 232 238 242 (constants 200 201 203)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

def ports : Ports :=
  ⟨11,pair 67 38 39,pair 169 175 179,pair 190 193 194,pair 252 190 191,184,189,192,none⟩

theorem scatter (a b c d : UInt64) : Scatter dot_kernel.body ports [(6,a),(8,b),(14,c),(32,d)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _ _ _ _)
  test _ _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a b c d : UInt64) : Gather dot_kernel.body ports [(6,a),(8,b),(14,c),(32,d)] where
  source := rfl
  sink := rfl
  tree := path (second _ _ _ _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
