import ExpLUT.MulWork

/-! Project the forward access stream onto its local operations. The exact global reads are reinserted against the stable table image. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Walk Runs Stable Resident globalInput Touch)
open ProductNTT (Node nodes events)

def proj : Node → List Touch
  | .read (.source i) => [.gather i]
  | .forward i .. => [.save i]
  | _ => []

def checked : Node → Bool
  | .read (.source _) | .forward .. => true
  | .read f => globalInput f
  | .src .. | .store .. => false
  | _ => true

def MulUpdate.touch (p : MulUpdate) (j : Nat) : Touch → List Access
  | .gather i => (Node.read (.source i)).events (setup p.L) (p.params j) (p.line j).a
  | .save i => (Node.forward i 0).events (setup p.L) (p.params j) (p.line j).a

def touches := unroll (fun i => [Touch.gather ((i+1)%16)]) 0 16 ++
    unroll (fun i => [Touch.save i]) 0 16

def MulUpdate.gatherAt (p : MulUpdate) (j i : Nat) := p.touch j (.gather ((i+1)%16))
def MulUpdate.saveAt (p : MulUpdate) (j i : Nat) := p.touch j (.save i)

variable {p : MulUpdate} {h : Heap} {m n : Bytes} {u : ByteMemory} {j : Nat}

private theorem tables (ok : p.Good) (data : Resident p.toLane u) (st : Stable h u m)
    (hj : j < p.L) (f : Switch.Input) (valid : globalInput f) :
    Runs p.toLane h m (ProductNTT.Node.events (setup p.L) (p.params j) (p.line j).a (.read f)) m := by
  have run := mul_fetch ok.ready data st hj f valid
  cases f with
  | source | shuffled => contradiction
  | q => exact run
  | weight z | pre z =>
    by_cases same : z = 32
    · subst z; exact run
    · simp only [ProductNTT.Node.events,ProductNTT.access,ProductNTT.specBase,
        ite_eq_right same,ProductNTT.Params.atPtr,ProductNTT.disp,Switch.Input.value] at run ⊢
      exact run

private theorem stableAt {xs} (w : Walk p.toLane h u m xs n) : Stable h u m := by
  cases w <;> assumption

private theorem insert (ok : p.Good) (data : Resident p.toLane u) (hj : j < p.L)
    (gs : List Node) (valid : gs.all checked)
    (walk : Walk p.toLane h u m ((gs.flatMap proj).flatMap (p.touch j)) n) :
    Walk p.toLane h u m (events (setup p.L) (p.params j) (p.line j).a gs) n := by
  induction gs generalizing m with
  | nil => exact walk
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    simp only [List.flatMap_cons,List.flatMap_append] at walk
    rw [events,List.flatMap_cons,← events]
    have stable : Stable h u m := stableAt (p := p) walk
    cases g with
    | read f =>
      cases f with
      | source =>
        cases walk with
        | next _ run tail => exact .next stable run (ih valid.2 tail)
      | _ => exact .next stable (tables ok data stable hj _ valid.1) (ih valid.2 walk)
    | store | src => simp [checked] at valid
    | forward =>
      cases walk with
      | next _ run tail => exact .next stable run (ih valid.2 tail)
    | _ => exact ih valid.2 walk

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Walk Runs Resident)
open ProductNTT (nodes)
open Switch (unroll)

theorem stage_order {p : MulUpdate} {h : Heap} {m n : Bytes} {u : ByteMemory} {j : Nat}
    (ok : p.Good) (data : Resident p.toLane u) (hj : j < p.L)
    (walk : Walk p.toLane h u m (unroll (p.gatherAt j) 0 16 ++ unroll (p.saveAt j) 0 16) n) :
    Runs p.toLane h m (p.stageF j) n := by
  have valid {L} (shape : L = 4 ∨ L = 7) :
      (nodes (setup L)).all checked = true ∧ (nodes (setup L)).flatMap proj = touches := by
    rcases shape with rfl|rfl <;> decide +kernel
  apply Walk.runs (u := u)
  apply MulStage.insert ok data hj _ (valid ok.ready.shape).1
  rw [(valid ok.ready.shape).2]
  exact walk

#print axioms stage_order
end ExpLUT
