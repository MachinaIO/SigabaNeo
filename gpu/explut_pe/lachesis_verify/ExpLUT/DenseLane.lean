import ExpLUT.PEPipeline

/-! Extract a specific lane of a linked production graph, retaining the
history that produced the bytes the lane actually reads. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay ExpLUT.Dense

namespace Dense

def symbol (s : Shape) (k : Kind) : String :=
  "_ZN6explut2pe7executeINS0_2PEILi" ++ toString s.limbs ++ "ELi" ++
    toString s.rows ++ "EE" ++ toString k.label.length ++ k.label ++ "EEEvT_i"

def Linked (p : Plan) (s : Shape) (src : Kind → String) :=
  ∀ k, decodeKernelText (src k) (some (symbol s k)) = .ok (p.kernel k)

/-- No publication barrier inside the launch. The register state starts
fresh on each lane, while all earlier lane bytes remain available. -/
inductive Earlier (b : Batch) (heap : List Alloc) : List Nat → Bytes → Bytes → Prop
  | nil (m) : Earlier b heap [] m m
  | next {i is m n r} : i < b.grid*b.dim →
      Complete (b.env heap i) (b.init heap) (b.env heap i).start m r →
      Earlier b heap is r.bytes n → Earlier b heap (i :: is) m n

private theorem takeLane {b heap order m n i}
    (pub : Published b heap order m n) (mem : i ∈ order) :
    ∃ pre post x r, order = pre ++ i :: post ∧ Earlier b heap pre m x ∧
      Complete (b.env heap i) (b.init heap) (b.env heap i).start x r ∧
      Published b heap post r.bytes n := by
  induction pub with
  | wait => simp at mem
  | @next j js a u v hj body rest ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst j
      exact ⟨[],js,a,v,rfl,.nil _,body,rest⟩
    obtain ⟨pre,post,x,r,eq,before,ok,after⟩ := ih h
    exact ⟨j::pre,post,x,r,by rw [eq]; rfl,.next hj body before,ok,after⟩

private theorem takeGrid {p s js m n st op count}
    (path : Steps p s js m n) (mem : (st,Action.grid op count) ∈ js) :
    ∃ pre post x y k ws,
      js = pre ++ (st,.grid op count) :: post ∧
      Steps p s pre m x ∧ packet p.toLayout s st x op = some (k,ws) ∧
      ((batch p k ws count).launch p.heap).Admits (p.kernel k) ∧
      Published (batch p k ws count) p.heap (List.range ((count+31)/32*32)) x y ∧
      Steps p s post y n := by
  induction path with
  | nil => simp at mem
  | @cpu stage host tail m n u valid rest ih =>
    obtain ⟨pre,post,x,y,k,ws,eq,before,h,admitGrid,pub,after⟩ := ih (by simpa using mem)
    exact ⟨(stage,.host host)::pre,post,x,y,k,ws,by rw [eq]; rfl,
      .cpu valid before,h,admitGrid,pub,after⟩
  | @gpu stage job size tail m n u kind words valid legal launch rest ih =>
    rcases List.mem_cons.mp mem with same|h
    · cases same
      exact ⟨[],tail,m,n,kind,words,rfl,.nil _,valid,legal,launch,rest⟩
    obtain ⟨pre,post,x,y,k,ws,eq,before,h,admitGrid,pub,after⟩ := ih h
    exact ⟨(stage,.grid job size)::pre,post,x,y,k,ws,by rw [eq]; rfl,
      .gpu valid legal launch before,h,admitGrid,pub,after⟩

end Dense

/-- All physical lanes of a successful graph prefix have entry-to-exit
runs of the linked code. The initial map of the selected lane is reached
from the empty store map by earlier complete jobs and lanes. -/
theorem dense_lane {p : Plan} {s : Shape} {m : Bytes} {src : Kind → String}
    (linked : Linked p s src) (ran : executePrefix p s = some m)
    {st op count i} (mem : (st,Action.grid op count) ∈ beforeDecode s)
    (bound : i < (count+31)/32*32) :
    ∃ pre post x y k ws first last u r,
      let b := batch p k ws count
      beforeDecode s = pre ++ (st,.grid op count) :: post ∧
      Steps p s pre {} x ∧ packet p.toLayout s st x op = some (k,ws) ∧
      decodeKernelText (src k) (some (symbol s k)) = .ok b.kernel ∧
      (b.launch p.heap).Admits b.kernel ∧
      b.order = first ++ i :: last ∧ Earlier b p.heap first x u ∧
      Complete (b.env p.heap i) (b.init p.heap) (b.env p.heap i).start u r ∧
      Published b p.heap last r.bytes y ∧ Steps p s post y m := by
  obtain ⟨pre,post,x,y,k,ws,eq,before,packet,legal,launch,after⟩ :=
    Dense.takeGrid (dense_prefix ran).1 mem
  obtain ⟨first,last,u,r,order,prior,body,rest⟩ := Dense.takeLane launch (List.mem_range.mpr bound)
  exact ⟨pre,post,x,y,k,ws,first,last,u,r,eq,before,packet,linked k,legal,order,prior,body,rest,after⟩

#print axioms dense_lane
end ExpLUT
