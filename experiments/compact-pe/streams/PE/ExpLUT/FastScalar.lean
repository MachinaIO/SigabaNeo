import PE.ExpLUT.FastScan

/-! # Straight-line scalar control programs -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (LaneOp)

inductive Cmd where
  | save (z a : String)
  | add (z a b : String)
  | sub (z a b : String)
  | sel (z c a b : String)
  | bit (z a : String) (bit : Size)

def Cmd.node : Cmd → Node
  | .save z a => .copy (ptr z) (ptr a) 1
  | .add z a b => Grid.add (ptr z) (ptr a) (ptr b)
  | .sub z a b => Grid.sub (ptr z) (ptr a) (ptr b)
  | .sel z c a b => .select (ptr z) (ptr c) (ptr a) (ptr b)
  | .bit z a i => .call ⟨WideDigit,WideDigit.tm⟩ ["K",1,i] [ptr a] [ptr z]

def script (ops : List Cmd) : Node := .seq (ops.map Cmd.node)

def Cmd.dst : Cmd → String
  | .save z _ | .add z .. | .sub z .. | .sel z .. | .bit z .. => z

def Cmd.refs : Cmd → List String
  | .save z a | .bit z a _ => [z,a]
  | .add z a b | .sub z a b => [z,a,b]
  | .sel z c a b => [z,c,a,b]

def Cmd.ok (c : Cmd) : Bool := c.refs.all (fun b => localNames.contains b)

def Cmd.val (κ : ℕ) (e : Env) (s : Bank D) : Cmd → ZMod D.q
  | .save _ a => s a 0
  | .add _ a b => s a 0 + s b 0
  | .sub _ a b => s a 0 - s b 0
  | .sel _ c a b => if s c 0 = 0 then s b 0 else s a 0
  | .bit _ a i => ↑(slice 1 (i.eval κ e) (s a 0).val)

def runCode (κ : ℕ) (e : Env) (s : Bank D) : List Cmd → Bank D
  | [] => s
  | c :: cs => runCode κ e (put s c.dst 0 (c.val κ e s)) cs

theorem cmd_run (hk : e "K" = D.K) (c : Cmd) (ok : c.ok = true) :
    Runs D κ p e c.node s (put s c.dst 0 (c.val κ e s)) := by
  cases c <;> simp only [Cmd.ok,Cmd.refs,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,List.contains_iff_mem] at ok
  · exact .copy_one (local_fits ok.1) (local_fits ok.2)
  · exact .add hk (local_fits ok.1) (local_fits ok.2.1) (local_fits ok.2.2)
  · exact .sub hk (local_fits ok.1) (local_fits ok.2.1) (local_fits ok.2.2)
  · exact .sel (local_fits ok.1) (local_fits ok.2.1)
      (local_fits ok.2.2.1) (local_fits ok.2.2.2)
  · exact .bit hk (local_fits ok.1) (local_fits ok.2)

theorem script_run (hk : e "K" = D.K) (ops : List Cmd)
    (ok : ops.all Cmd.ok = true := by decide) :
    Runs D κ p e (script ops) s (runCode κ e s ops) := by
  induction ops generalizing s with
  | nil => exact .nil
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (cmd_run hk c ok.1) (ih ok.2)

theorem script_keep (κ : ℕ) (e : Env) (s : Bank D) (ops : List Cmd) :
    Preserves s (runCode κ e s ops) (ops.map Cmd.dst) := by
  induction ops generalizing s with
  | nil => exact fun _ _ => rfl
  | cons c cs ih => exact (put_frame _ _ _ _).chain (ih _)

theorem scalar (κ : ℕ) (h : Bounds D p e r R v) (s : Bank D) (ops : List Cmd)
    (ok : ops.all Cmd.ok = true := by decide) :
    ∃ t, Flow D κ p e (script ops) s t ∧ Preserves s t (ops.map Cmd.dst) ∧
      ∀ b, t b 0 = runCode κ e s ops b 0 :=
  ⟨_,.base (script_run h.k ops ok),script_keep κ e s ops,fun _ => rfl⟩

theorem mux (κ : ℕ) (h : Bounds D p e r R v) (z c a b : String)
    (ha : Has (s a) 0 (2^R) x) (hb : Has (s b) 0 (2^R) y)
    (hz : z ∈ localNames := by decide) (hc : c ∈ localNames := by decide)
    (h₁ : a ∈ localNames := by decide) (h₂ : b ∈ localNames := by decide)
    (hn : c ≠ z := by decide) :
    ∃ t, Flow D κ p e (Timeline.mux z c a b) s t ∧ Preserves s t [z] ∧
      Has (t z) 0 (2^R) (if s c 0 = 0 then y else x) := by
  obtain ⟨t,r',f',h'⟩ := Timeline.mux_run (κ := κ) h hz hc h₁ h₂ hn ha hb
  exact ⟨t,.base r',f',h'⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
