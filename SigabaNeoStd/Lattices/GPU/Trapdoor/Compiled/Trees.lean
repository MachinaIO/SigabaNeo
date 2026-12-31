import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst

/-!
# Register maps for each reduction in the extracted PTX
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

namespace Dot

theorem first (base w : ℕ) (tid a b c : Value) :
    Tree (kernel base w).body [(9,tid),(8,a),(12,b),(16,c)] (pair 132 145 149)
      [pair 30 34 33,
       pair 53 53 58 (constants 37 38 40),
       pair 73 77 81 (constants 37 38 40),
       pair 93 100 104 (constants 37 38 40),
       pair 112 122 126 (constants 37 38 40)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (base w : ℕ) (tid a b c : Value) :
    Tree (kernel base w).body [(9,tid),(8,a),(12,b),(16,c)] (pair 215 160 161)
      [pair 153 163 164,
       pair 176 186 190 (constants 170 171 173),
       pair 195 208 212 (constants 170 171 173)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end Dot

namespace NormV

theorem first (base w : ℕ) (tid a : Value) :
    Tree (kernel base w).body [(8,tid),(1,a)] (pair 136 146 150)
      [pair 34 35 34,
       pair 57 54 59 (constants 38 39 41),
       pair 77 78 82 (constants 38 39 41),
       pair 97 101 105 (constants 38 39 41),
       pair 116 123 127 (constants 38 39 41)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (base w : ℕ) (tid a : Value) :
    Tree (kernel base w).body [(8,tid),(1,a)] (pair 219 161 162)
      [pair 157 164 165,
       pair 180 187 191 (constants 171 172 174),
       pair 199 209 213 (constants 171 172 174)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end NormV

namespace DecisionFirst

theorem first (tid a b c d : Value) :
    Tree decision_first_kernel.body [(12,tid),(6,a),(7,b),(9,c),(14,d)] (pair 129 131 135)
      [pair 27 17 18,
       pair 50 39 44 (constants 23 24 26),
       pair 70 63 67 (constants 23 24 26),
       pair 90 86 90 (constants 23 24 26),
       pair 109 108 112 (constants 23 24 26)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a b c d : Value) :
    Tree decision_first_kernel.body [(12,tid),(6,a),(7,b),(9,c),(14,d)] (pair 212 146 147)
      [pair 150 149 150,
       pair 173 172 176 (constants 156 157 159),
       pair 192 194 198 (constants 156 157 159)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end DecisionFirst

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
