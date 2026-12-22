import PE.ExpLUT.Practical.CircuitFast.Graph

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open Std.Sat CoinLoader.Gates Turing
variable (g : Graph) (σ : BVExpr.Assignment)

/-- One preloaded bit per atom. The content of all non-atom slots is irrelevant. -/
def preload : List Bool :=
  List.ofFn fun i : Fin g.decls.size =>
    match g.decls[i.val] with
    | .atom x => (σ.get x.var).bv.getLsbD x.idx.val
    | _ => false

theorem preload_ok : init g σ {mem := tapeOfList (preload g σ)} := by
  intro j h x e
  simp [tapeOfList_ofNat,preload,h,e]

def emitBit (r : g.Ref) : Gate (g.decls.size+1) :=
  ⟨cell g r.gate, fun a _ b => {acc:=a,emit:=some (xor (b.getD false) r.invert)}⟩

theorem outputs (l : List g.Ref) (s : Store) (h : ready g σ s g.decls.size) :
    ((l.map (emitBit g)).foldl (evalGate []) s).out =
      s.out ++ l.map (fun i => AIG.denote σ.toAIGAssignment ⟨g,i⟩) := by
  induction l generalizing s with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,ih (evalGate [] s (emitBit g i)) h]
    simp only [evalGate,update,emitBit,cell,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.hgate),
      h i.gate i.hgate i.hgate,Option.getD_some,Option.toList_some,List.map_cons,List.append_assoc]
    rfl

def instructions (v : AIG.RefVec g w) :=
  code g g.decls.size le_rfl ++ (List.ofFn fun i : Fin w => v.get i.val i.isLt).map (emitBit g)

theorem length (v : AIG.RefVec g w) :
    (instructions g v).length = 3*g.decls.size+w := by
  rw [instructions,List.length_append,List.length_map,List.length_ofFn,code_length,mul_comm]

theorem instructions_ok (v : AIG.RefVec g w) :
    eval [] (instructions g v) (preload g σ) =
      List.ofFn fun i : Fin w => AIG.denote σ.toAIGAssignment ⟨g,v.get i.val i.isLt⟩ := by
  obtain ⟨e,b,_⟩ := sweep g σ _ (preload_ok g σ) le_rfl
  rw [eval,instructions,List.foldl_append,outputs g σ _ _ b,e,List.nil_append,List.map_ofFn]
  rfl

def graph (x : BVExpr w) : AIG.RefVecEntry BVBit w :=
  (BVExpr.bitblast AIG.empty ⟨x,BVExpr.Cache.empty⟩).result.val

def gates (x : ZExpr) := instructions (graph x.term).aig (graph x.term).vec

theorem gates_ok (x : ZExpr) :
    eval [] (gates x) (preload (graph x.term).aig σ) =
      List.ofFn fun i : Fin (x.bits+1) => (BitVec.ofInt (x.bits+1) (x.value σ)).getLsbD i.val := by
  rw [gates,instructions_ok]
  congr 1
  funext i
  have h := BVExpr.denote_bitblast AIG.empty ⟨x.term,BVExpr.Cache.empty⟩ σ
    (BVExpr.Cache.Inv_empty _) i.val i.isLt
  refine h.trans ?_
  simp only [ZExpr.value,BitVec.ofInt_toInt]

end
end ExpLUTSaved.KeyNet.Fast.Emit
