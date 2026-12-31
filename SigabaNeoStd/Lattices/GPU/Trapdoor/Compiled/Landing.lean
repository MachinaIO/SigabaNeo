import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Trees
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bridge

/-!
# Instruction addresses, branch predicates and live registers across the CTA barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

namespace Dot

def ports : Ports :=
  ⟨9,pair 30 34 33,pair 132 145 149,pair 153 163 164,pair 215 160 161,154,159,162⟩

theorem scatter (a b c : UInt64) : Scatter dot_kernel.body ports [(8,a),(12,b),(16,c)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _ _ _)
  test _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a b c : UInt64) : Gather dot_kernel.body ports [(8,a),(12,b),(16,c)] where
  source := rfl
  sink := rfl
  tree := path (second _ _ _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Dot

namespace NormV

def ports : Ports :=
  ⟨8,pair 34 35 34,pair 136 146 150,pair 157 164 165,pair 219 161 162,155,160,163⟩

theorem scatter (a : UInt64) : Scatter norm_v_kernel.body ports [(1,a)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _)
  test _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a : UInt64) : Gather norm_v_kernel.body ports [(1,a)] where
  source := rfl
  sink := rfl
  tree := path (second _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,trivial⟩⟩

end NormV

namespace Norm

def ports : Ports :=
  ⟨5,pair 30 8 7,pair 132 137 141,pair 152 154 155,⟨204,152,none,[]⟩,146,151,153⟩

theorem scatter (a : UInt64) : Scatter norm_kernel.body ports [(4,a)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _)
  test _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a : UInt64) : Gather norm_kernel.body ports [(4,a)] where
  source := rfl
  sink := rfl
  tree := path (second _ _)
  warp _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,trivial⟩⟩
  done := rfl
  target _ _ := ⟨rfl,rfl,rfl,trivial⟩
  lane _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  zero := rfl
  empty _ _ := ⟨rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  next := rfl
  fetch _ _ _ _ _ _ rd := ⟨rfl,rd,⟨rfl,rfl,rfl,rfl,trivial⟩⟩

end Norm

namespace DecisionFirst

def ports : Ports :=
  ⟨12,pair 27 17 18,pair 129 131 135,pair 150 149 150,pair 212 146 147,140,145,148⟩

theorem scatter (a b c d : UInt64) : Scatter decision_first_kernel.body ports [(6,a),(7,b),(9,c),(14,d)] where
  source := rfl
  sink := rfl
  tree _ := path (first _ _ _ _ _)
  test _ _ := ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  branch := rfl
  skip _ _ _ := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  len := rfl
  save _ _ _ _ _ _ wr := ⟨wr,⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  sync := rfl

theorem gather (a b c d : UInt64) : Gather decision_first_kernel.body ports [(6,a),(7,b),(9,c),(14,d)] where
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

end DecisionFirst

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
