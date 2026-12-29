import PE.ExpLUT.FastBank

/-! # Linear-work stable selection in an arbitrary circuit frame -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}


open StableRoute (vals flag)
variable {F S : ℕ} {src dst a z : String} {f u : ℕ → Bool}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m}

def route (z src dst a : String) : Node :=
  .call ⟨StableRoute.component,StableRoute.impl⟩ ["F","K"]
    [ptr dst,ptr "ones",ptr src,ptr "ones",ptr a] [ptr z]

def Flags (x : Mem D) (F : ℕ) (f : ℕ → Bool) :=
  Has x 0 F (fun i => flag D (f i))

def Units (s : Bank D) (F : ℕ) := Has (s "ones") 0 F (fun _ => 1)

set_option maxHeartbeats 1500000 in
theorem route_run (room : Sweep.Room D p e F) (nz : 0 < F)
    (hz : z ∈ localNames) (hs : src ∈ localNames) (ht : dst ∈ localNames) (ha : a ∈ localNames)
    (ho : Units s F) (hf : Flags (s src) F f) (hg : Flags (s dst) F u) (hx : Has (s a) 0 F x) :
    Flow D κ p e (route z src dst a) s (Sweep.writes s z F (StreamRoute.route 0 F f u x)) := by
  apply Flow.block
  intro S m _ _ _ _ H hb hc hk st hst
  have hout := addr (κ := κ) room nz hz
  refine ⟨_,?_,store_values (StreamRoute.route 0 F f u x) hst hout⟩
  have one := read (m := m) hst (addr (κ := κ) (b := "ones") room nz (by decide)) ho
  have rd := read (m := m) hst (addr (κ := κ) room nz ht) hg
  have rs := read (m := m) hst (addr (κ := κ) room nz hs) hf
  have rx := read (m := m) hst (addr (κ := κ) room nz ha) hx
  have wrt := write (m := m) (StreamRoute.route 0 F f u x) hb hst hout hk
  have par : (["F","K"] : List Size).map (fun sz => sz.eval κ e) = [F,D.K] := by
    simp [Size.eval,room.f,hk]
  have count : ("F" : Size).eval 0 (StableRoute.component.env [F,D.K]) = F := rfl
  have width : ("K" : Size).eval 0 (StableRoute.component.env [F,D.K]) = D.K := rfl
  have req : ∀ xs, StableRoute.component.require [F,D.K] xs = true := fun _ => rfl
  have rand : StableRoute.component.randAt [F,D.K] = 0 := rfl
  have val : ∀ l₁ l₂ l₃ l₄ l₅ cs, StableRoute.component.meaning [F,D.K] [l₁,l₂,l₃,l₄,l₅] cs =
      [StableRoute.routeWords F D.K l₁ l₂ l₃ l₄ l₅] := by intros; rfl
  have ports : StableRoute.component.inputs =
      [Ops.pt "dst" "F" "K",Ops.pt "dstBase" "F" "K",
       Ops.pt "src" "F" "K",Ops.pt "srcBase" "F" "K",
       Ops.pt "data" "F" "K"] := rfl
  have out : StableRoute.component.outputs.length = 1 := rfl
  rw [route,Node.run]
  simp only [ports,out,par,Ops.pt,count,width,List.length_cons,List.length_nil,
    and_self,guardM,decide_true,ite_true,LawfulFailure.pure_eq,
    pure_bind,List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,rd,one,rs,rx,
    bind_pure,List.all_cons,List.all_nil,vals_all,Bool.and_true,req,rand,hc,val,
    StableRoute.machine_eq,List.foldlM_cons,List.foldlM_nil,wrt]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
