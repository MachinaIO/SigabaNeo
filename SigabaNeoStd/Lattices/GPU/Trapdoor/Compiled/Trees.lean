import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNorm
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

theorem first (tid a b c : Value) :
    Tree dot_kernel.body [(9,tid),(8,a),(12,b),(16,c)] (pair 132 145 149)
      [pair 30 34 33,
       pair 53 53 58 (constants 37 38 40),
       pair 73 77 81 (constants 37 38 40),
       pair 93 100 104 (constants 37 38 40),
       pair 112 122 126 (constants 37 38 40)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a b c : Value) :
    Tree dot_kernel.body [(9,tid),(8,a),(12,b),(16,c)] (pair 215 160 161)
      [pair 153 163 164,
       pair 176 186 190 (constants 170 171 173),
       pair 195 208 212 (constants 170 171 173)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end Dot

namespace NormV

theorem first (tid a : Value) :
    Tree norm_v_kernel.body [(8,tid),(1,a)] (pair 136 146 150)
      [pair 34 35 34,
       pair 57 54 59 (constants 38 39 41),
       pair 77 78 82 (constants 38 39 41),
       pair 97 101 105 (constants 38 39 41),
       pair 116 123 127 (constants 38 39 41)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a : Value) :
    Tree norm_v_kernel.body [(8,tid),(1,a)] (pair 219 161 162)
      [pair 157 164 165,
       pair 180 187 191 (constants 171 172 174),
       pair 199 209 213 (constants 171 172 174)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end NormV

namespace Norm

theorem first (tid a : Value) :
    Tree norm_kernel.body [(5,tid),(4,a)] (pair 132 137 141)
      [pair 30 8 7,
       pair 53 45 50 (constants 29 30 32),
       pair 73 69 73 (constants 29 30 32),
       pair 93 92 96 (constants 29 30 32),
       pair 112 114 118 (constants 29 30 32)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

theorem second (tid a : Value) :
    Tree norm_kernel.body [(5,tid),(4,a)] ⟨204,152,none,[]⟩
      [pair 152 154 155,
       pair 175 177 181 (constants 161 162 164),
       pair 194 199 203 (constants 161 162 164)] := by
  exact ⟨ptx_tree_round,ptx_tree_round,ptx_tree_round,trivial⟩

end Norm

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
