import ExpLUT.FlowFactorABI

/-! Launch words from concrete parameter bytes, at any point between grid stores. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

def argBytes (name : String) (k : Nat) : Word :=
  (List.range k).map fun j => Loc.byte name none j

def FactorJob.Arg (s : FactorJob) (i : Nat) (m : Bytes) (k a v : Nat) : Prop :=
  ∃ l, (s.env i).elems (.sp .param) k 1 a = some [l] ∧ Backed s.init m [l] ∧
    readLE s.init m l = some v ∧ Accepts (s.accept i) (readLog [l] [(.num v,v)])

theorem factor_arg_bytes {s : FactorJob} {i k a v : Nat} {m : Bytes} (name : String)
    (fr : Fresh m) (hv : v < 2^(8*k))
    (loc : (s.env i).elems (.sp .param) k 1 a = some [argBytes name k])
    (hi : ∀ b, s.init (.byte name none b) = .num (bits v (8*b) 8)) :
    s.Arg i m k a v := by
  have eq (j : Nat) : getByte s.init m (Loc.byte name none j) = some (byteOf v j).val := by
    have he : bits v (8*j) 8 = (byteOf v j).val := rfl
    simp [getByte,fr name j,hi,he,(byteOf v j).isLt]
  refine ⟨_,loc,?_,replay_read_bytes hv ?_,?_⟩
  · intro l hl x hx
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,eq _⟩
  · simp [argBytes,List.map_map,Function.comp_def,eq]
  · simp [Accepts,FactorJob.accept,Dense.checkEvent,readLog,argBytes,
      List.all_eq_true,Dense.checkLoad]

theorem factor_args {s : FactorJob} {i k a v : Nat} {m : Bytes}
    (layout : s.Layout) (fr : Fresh m)
    (arg : (if k = 8 ∧ a = 262144 then some s.base else
      if k = 4 ∧ a = 524288 then some 16 else none) = some v) :
    s.Arg i m k a v := by
  have fix (k a : Nat) : (s.env i).elems (.sp .param) k 1 a =
      ((scalarLaunch ⟨0,1,by decide⟩ (fun _ => none) []).env (factorKernel s.wide []) 0 0).elems
        (.sp .param) k 1 a := by unfold Env.elems; rfl
  split at arg
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    cases arg
    refine factor_arg_bytes (factorName s.wide ++ "_param_0") fr ?_ ?_ ?_
    · have := layout.room; omega
    · rw [fix]; cases s.wide <;> decide +kernel
    · intro b; rcases s with ⟨u,_,_,_,_⟩; cases u <;> rfl
  · split at arg
    next h =>
      obtain ⟨rfl,rfl⟩ := h
      cases arg
      refine factor_arg_bytes (factorName s.wide ++ "_param_1") fr (by decide) ?_ ?_
      · rw [fix]; cases s.wide <;> decide +kernel
      · intro b; rcases s with ⟨u,_,_,_,_⟩; cases u <;> rfl
    · contradiction

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_arg_bytes
#print axioms Flow.factor_args
end ExpLUT
