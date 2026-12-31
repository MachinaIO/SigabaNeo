import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bridge

/-!
# The two shuffle trees and shared-memory exchange of norm_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

variable {w : ℕ}

theorem first (tid a : Value) :
    Tree (kernel w).body [(5,tid),(4,a)] (pair 132 137 141)
      [pair 30 8 7,
       pair 53 45 50 (constants 29 30 32),
       pair 73 69 73 (constants 29 30 32),
       pair 93 92 96 (constants 29 30 32),
       pair 112 114 118 (constants 29 30 32)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a : Value) :
    Tree (kernel w).body [(5,tid),(4,a)] ⟨204,152,none,[]⟩
      [pair 152 154 155,
       pair 175 177 181 (constants 161 162 164),
       pair 194 199 203 (constants 161 162 164)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩


def ports : Ports :=
  ⟨5,pair 30 8 7,pair 132 137 141,pair 152 154 155,⟨204,152,none,[]⟩,146,151,153⟩

theorem scatter (w : ℕ) (a : UInt64) : Scatter (kernel w).body ports [(4,a)] where
  source := rfl
  sink := rfl
  tree _ := path (first (w := w) _ _)
  test _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (w : ℕ) (a : UInt64) : Gather (kernel w).body ports [(4,a)] where
  source := rfl
  sink := rfl
  tree := path (second (w := w) _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,trivial⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
