import PE.ExpLUT.Practical.CircuitUniformLayers
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

namespace Scan
variable (p : Scan) {S : Stage} {x w : List Bool}

theorem init_keep (s : Mem) (m t : ℕ) (h : j < p.loc m t) :
    exec (p.init m t) s j = s j := by
  rw [init,exec_cons,Param.untouched _ _ _ (by omega),copy_run,Function.update_of_ne h.ne]

theorem init_fetch (s : Mem) (m t : ℕ) :
    fetch (exec (p.init m t) s) (p.loc m t) p.q = if s (p.check m t) then p.seed else [] := by
  rw [init,exec_cons,fetch,Param.untouched _ _ _ (by omega),copy_run,Function.update_self]
  split
  · apply eq_slice _ _ rfl
    intro i hi
    rw [Param.loaded _ _ _ _ hi,List.getElem?_eq_getElem hi]; rfl
  · rfl

theorem loop_keep (s : Mem) (m t : ℕ) (h : j < p.loc m t) :
    exec (p.loop m t) s j = s j := by
  rw [loop,exec_append,p.preserved _ h,p.init_keep _ _ _ h]

theorem run (v : p.Valid S) (h : Initial m (p.size t) x w s) :
    fetch (exec (p.loop m t) s) (p.loc m t) p.q =
      if x.length = p.size t then p.iterate S x t else [] := by
  rw [loop,exec_append,p.layers v _ _ _ _ (fun _ e => List.mem_range.mp e),
    p.init_fetch,check,h.check]
  simp only [decide_eq_true_eq]
  split
  · rename_i e
    have a : slice (exec (p.init m t) s) m (p.size t) = x := by
      apply eq_slice _ _ e
      intro j hj
      rw [p.init_keep _ _ _ (by unfold loc check; omega),h.inputs _ hj]
    rw [a]
    rfl
  · have a (l : List ℕ) (x : List Bool) : l.foldl (p.act S x t) [] = [] := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.foldl_cons,act,ite_eq_left rfl,ih]
    exact a _ _

end Scan
end ExpLUTSaved.Uniform.Depth
