import PE.ExpLUT.Practical.Reliability.CalendarFold

/-! The two-slot indexed CUDA retry schedule and the complete adaptive finite GPV traversal. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Twin
open Compact GPV
set_option maxRecDepth 2250

def empty : Draws calendar := ⟨0,0⟩

def both (l : List Packet) (v : R calendar) (j : ℕ) (i : Lane) :=
  (Lookup.read (Job.parameters v (lo i) empty) l (base j i) 128).bind fun t =>
    (Lookup.read (Job.parameters v (hi i) (write (lo i) empty t)) l (base j i+384) 128).map
      (fun a => (t,a))

def process (l : List Packet) (v : R calendar) (j : ℕ) (i : Lane) :=
  Batch.pair
    (fun u => (Lookup.probe (Job.parameters v (lo i) empty) l (base j i+3*u)).join)
    (fun t u =>
      (Lookup.probe (Job.parameters v (hi i) (write (lo i) empty t))
        l (base j i+384+3*u)).join.map (fun a => (t,a)))

theorem run (l : List Packet) (v : R calendar) (j : ℕ) (i : Lane) :
    Batch.single (process l v j i) 256 (0,0) = both l v j i := by
  rw [process,Batch.paired,both,Lookup.read]
  refine congrArg (Option.bind _) ?_
  funext t
  rw [Lookup.read,Cursor.map_first]

theorem cons (l : List Packet) (v : R calendar) (j : ℕ) (i : Lane) (es : List (Event calendar))
    (D : Draws calendar) (h : FastWords.Start D i.1 i.2) :
    Job.steps l v (lo i::hi i::es) D (base j i) =
    (both l v j i).bind fun w => Job.steps l v es (put D i w) (base j i+384+384) := by
  simp only [Job.steps,both,Option.bind_assoc,Option.bind_map,low v D,high v D i _ h,
    Function.comp_def,put,empty]

theorem pairs (l : List Packet) (v : R calendar) (j pos : ℕ)
    (xs : List Lane) (D : Draws calendar)
    (hd : ∀ i ∈ xs, FastWords.Start D i.1 i.2) (hn : xs.Nodup) (ha : Aligned j xs pos) :
    Job.steps l v (xs.flatMap fun i => [lo i,hi i]) D pos = fold (both l v j) xs D := by
  induction xs generalizing pos D with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.cons_append,List.singleton_append,ha.head,
      cons l v j i _ D (hd _ List.mem_cons_self),fold]
    refine congrArg (Option.bind _) ?_
    funext w
    obtain ⟨hnot,hxs⟩ := List.nodup_cons.mp hn
    have ht := ha.tail
    rw [ha.head] at ht
    apply ih _ _ _ hxs ht
    intro k hk
    exact fresh (i := i) (k := k) (fun he => hnot (he ▸ hk)) w (hd k (List.mem_cons_of_mem i hk))

def calls (l : List Packet) (v : R calendar) (j : ℕ) :=
  gather fun i : Lane => Batch.single (process l v j i) 256 (0,0)

theorem steps_eq (l : List Packet) (v : R calendar) (j : ℕ) :
    (calls l v j).map realize = Job.steps l v (schedule calendar) ⟨0,0⟩ j := by
  rw [schedule_pairs,pairs l v j j order _ (fun _ _ _ => rfl) distinct (aligned j),assembled]
  simp only [calls,run]

theorem grid (l : List Packet) (v : R calendar) (j : ℕ)
    (xs : List Lane) (full : ∀ i, i ∈ xs)
    (m : Batch.Memory (Lane × (ℕ × ℕ)))
    (h : Batch.loaded m 0 (Batch.attach (fun _ => (0,0)) xs)) :
    Batch.Same ((calls l v j).map fun w => Batch.attach w xs)
      (Batch.phase (process l v j) 256 xs m) := by
  unfold calls
  exact Batch.phase_spec (process l v j) 256 (fun _ => (0,0)) xs full h

#print axioms steps_eq
#print axioms grid
end Twin

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
