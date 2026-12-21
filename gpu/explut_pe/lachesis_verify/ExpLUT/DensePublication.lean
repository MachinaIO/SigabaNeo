import ExpLUT.DenseLayout

/-! From a per-byte condition on actual successful Lachesis records to
concrete grid publication. The footprint test never mentions a projected
trace, interleaving, replay permutation, or final image. -/

namespace ExpLUT
open LachesisReplayLink
namespace Dense

abbrev RawLoc := Lachesis.Front.Loc
abbrev RawEvent := Lachesis.Ev RawLoc
abbrev RawStep := Lachesis.StepOut RawLoc

/-- There are no writable shared variables or parameter stores. Private
storage has both the actual block number and the actual thread number. -/
def ByteOK (h : Heap) (d i : Nat) (access : Nat → Nat → Prop) : RawLoc → Prop
  | .heap k j => (∃ a, h[k]? = some a ∧ j < a.size) ∧ access k j
  | .byte _ place _ => place = privatePlace d i
  | _ => False

def Param (x : RawLoc) : Prop := ∃ name j, x = .byte name none j

inductive AccessOK (h : Heap) (d i : Nat) (write read : Nat → Nat → Prop) :
    RawEvent → Prop
  | exit : AccessOK h d i write read .exit
  | load {xs n} : (∀ x ∈ xs, Param x ∨ ByteOK h d i read x) →
      AccessOK h d i write read (.acc ⟨xs,.read .weak .ret (.num n)⟩)
  | store {xs n} : (∀ x ∈ xs, ByteOK h d i write x) →
      AccessOK h d i write read (.acc ⟨xs,.write .weak n⟩)

/-- The remaining per-kernel obligation for an instruction proof. A witness
is a real entry-to-exit path that also passed its actual byte fold. -/
def Accesses (b : Replay.Batch) (h : Heap) (start : Memory) (write read : Nat → Nat → Nat → Prop) :=
  ∀ i, i < b.grid*b.dim → ∀ rs f, controlAt (b.env h i) (rs ++ [done]) f →
    ∀ m n, AtLane b h start i m → (rs ++ [done]).foldlM (Replay.publish (b.init h)) m = some n →
    ∀ r ∈ rs, ∀ e ∈ r.own.flatten, AccessOK h b.dim i (write i) (read i) e

def Footprint (p : Plan) (s : Shape) (st : Stage) (op : Work) (count : Nat) (b : Replay.Batch) (start : Memory) :=
  let out := targets p.toLayout s st op count
  Accesses b p.heap start (fun i k j => peOwn out count i (absAddr p.heap k j))
    (fun i k j => peRead out count i (absAddr p.heap k j))

def Classified (p : Plan) (s : Shape) :=
  ∀ st op n m, AtGrid p s st op n m →
    Room p.toLayout s st op n ∧
    ∀ k ws, packet p.toLayout s st m op = some (k,ws) →
      Footprint p s st op n (batch p k ws n) m

private def loc : RawLoc → ExpLUTReplay.Loc
  | .heap k j => .heap k j
  | .byte v p j => .byte v p j
  | _ => .heap 0 0

private def project : RawEvent → ExpLUTReplay.Event
  | .acc ⟨ls,.read .weak .ret (.num n)⟩ => ⟨ls.map loc,some n,none⟩
  | .acc ⟨ls,.write .weak n⟩ => ⟨ls.map loc,none,some n⟩
  | _ => ⟨[],none,none⟩

private def projectStep (s : RawStep) : ExpLUTReplay.StepOut :=
  ⟨s.own.map (List.map project)⟩

private theorem map_id_on {X : Type} (f : X → X) (xs : List X)
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  exact (List.map_congr_left h).trans (List.map_id xs)

variable {b : Replay.Batch} {h : Heap} {p : Policy} {i : Nat}

private theorem ro {x : RawLoc} (ok : Param x ∨ ByteOK h b.dim i (p.touches i) x) :
    key (loc x) = x ∧ (machine b h p).touch i (loc x) := by
  rcases ok with ⟨v,j,rfl⟩|ok
  · exact ⟨rfl,.inl rfl⟩
  cases x <;> simp [ByteOK] at ok
  · exact ⟨rfl,.inr ok⟩
  · exact ⟨rfl,ok.2⟩

private theorem rwByte (own : ∀ i k j, p.writes i k j → p.touches i k j)
    {x : RawLoc} (ok : ByteOK h b.dim i (p.writes i) x) :
    key (loc x) = x ∧ (machine b h p).write i (loc x) ∧ (machine b h p).touch i (loc x) := by
  cases x <;> simp [ByteOK] at ok
  · exact ⟨rfl,ok,.inr ok⟩
  · exact ⟨rfl,ok.2,own _ _ _ ok.2⟩

private theorem classify (own : ∀ i k j, p.writes i k j → p.touches i k j)
    {e : RawEvent} (ok : AccessOK h b.dim i (p.writes i) (p.touches i) e) :
    encode (project e) = e ∧ plain (project e) ∧
    (∀ l ∈ (project e).writes, (machine b h p).write i l) ∧
    (∀ l ∈ (project e).locs, (machine b h p).touch i l) := by
  cases ok with
  | exit => simp [project,encode,plain,ExpLUTReplay.Event.writes]
  | @load xs n good =>
    have on := fun x hx => ro (b := b) (p := p) (good x hx)
    have eq := map_id_on (key ∘ loc) xs (fun x hx => (on x hx).1)
    refine ⟨by simp [encode,project,List.map_map,eq],.inr rfl,?_,?_⟩
    · simp [ExpLUTReplay.Event.writes,project]
    · intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      exact (on x hx).2
  | @store xs n good =>
    have on := fun x hx => rwByte (b := b) own (good x hx)
    have eq := map_id_on (key ∘ loc) xs (fun x hx => (on x hx).1)
    refine ⟨by simp [encode,project,List.map_map,eq],.inl rfl,?_,?_⟩
    · intro l hl
      change l ∈ xs.map loc at hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      exact (on x hx).2.1
    · intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      exact (on x hx).2.2

private theorem units {init m n rs} (mem : List.foldlM (Replay.publish init) m rs = some n) :
    ∀ r ∈ rs, r.unit = [] := by
  induction rs generalizing m with
  | nil => simp
  | cons s ss ih =>
    rw [List.foldlM_cons] at mem
    cases v : Replay.publish init m s with
    | none => simp [v] at mem
    | some u =>
      rw [v] at mem
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · unfold Replay.publish at v
        split at v
        · assumption
        · contradiction
      exact ih (m := u) mem r hr

private theorem projectTrace {m n : Memory} {rs : List RawStep}
    (own : ∀ i k j, p.writes i k j → p.touches i k j)
    (good : ∀ r ∈ rs, ∀ e ∈ r.own.flatten, AccessOK h b.dim i (p.writes i) (p.touches i) e)
    (mem : (rs ++ [done]).foldlM (Replay.publish (b.init h)) m = some n) :
    ∃ t : List ExpLUTReplay.StepOut, rs = t.map LachesisReplayLink.step ∧
      Supported (t ++ [ExpLUTReplay.done]) ∧
      ExpLUTReplay.Transfer.Fits (machine b h p) i (t ++ [ExpLUTReplay.done]) := by
  have all (s : ExpLUTReplay.StepOut) (hs : s ∈ rs.map projectStep ++ [ExpLUTReplay.done])
      (e : ExpLUTReplay.Event) (he : e ∈ s.own.flatten) :
      plain e ∧ (∀ l ∈ e.writes, (machine b h p).write i l) ∧
        (∀ l ∈ e.locs, (machine b h p).touch i l) := by
    rcases List.mem_append.mp hs with hr|last
    · obtain ⟨r,hraw,rfl⟩ := List.mem_map.mp hr
      change e ∈ (r.own.map (List.map project)).flatten at he
      rw [← List.map_flatten] at he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact (classify (b := b) own (good r hraw a ha)).2
    · have hlast := List.mem_singleton.mp last
      subst s
      simp [ExpLUTReplay.done] at he
      subst e
      simp [plain,ExpLUTReplay.Event.writes]
  refine ⟨rs.map projectStep,?_,fun s hs e he => (all s hs e he).1,?_⟩
  · rw [List.map_map]
    symm
    apply map_id_on
    intro r hr
    have hu := units mem r (List.mem_append_left _ hr)
    have groups : (r.own.map (List.map project)).map (List.map encode) = r.own := by
      rw [List.map_map]
      apply map_id_on
      intro row hrow
      change (row.map project).map encode = row
      rw [List.map_map]
      exact map_id_on _ _ fun e he =>
        (classify (b := b) own (good r hr e (List.mem_flatten.mpr ⟨row,hrow,he⟩))).1
    change LachesisReplayLink.step (projectStep r) = r
    cases r
    simp_all only [projectStep,LachesisReplayLink.step]
  · intro e he
    obtain ⟨s,hs,hmem⟩ := List.mem_flatMap.mp he
    exact (all s hs e hmem).2

private theorem covered {start : Memory} (own : ∀ i k j, p.writes i k j → p.touches i k j)
    (access : Accesses b h start p.writes p.touches) : Covered b h p start := by
  intro i hi rs f ctl m n reached mem
  exact projectTrace (b := b) own (access i hi rs f ctl m n reached mem) mem

end Dense

theorem dense_project_trace {b : Replay.Batch} {h i m n} {p : Policy} {f : Replay.Frame}
    {rs : List Dense.RawStep} (own : ∀ i k j, p.writes i k j → p.touches i k j)
    (ctl : controlAt (b.env h i) (rs ++ [done]) f)
    (good : ∀ r ∈ rs, ∀ e ∈ r.own.flatten,
      Dense.AccessOK h b.dim i (p.writes i) (p.touches i) e)
    (mem : (rs ++ [done]).foldlM (Replay.publish (b.init h)) m = some n) :
    ∃ t : List ExpLUTReplay.StepOut,
      ExpLUTReplay.Transfer.cert (machine b h p) i (t ++ [ExpLUTReplay.done]) ∧
      (machine b h p).commit m (t ++ [ExpLUTReplay.done]) = some n := by
  obtain ⟨t,rfl,sup,fit⟩ := Dense.projectTrace (b := b) own good mem
  have map : (t ++ [ExpLUTReplay.done]).map step = t.map step ++ [done] := by
    rw [List.map_append]; rfl
  rw [← map] at ctl mem
  exact ⟨t,⟨⟨sup,f,ctl⟩,fit⟩,mem⟩

#print axioms dense_project_trace

/-- A successful prefix and raw footprints suffice at every GPU node in the
actual host history. The serial permutations have real Published witnesses. -/
theorem dense_publication {p : Dense.Plan} {s : Shape} {n : Replay.Bytes}
    (profile : s.dense) (ran : Dense.executePrefix p s = some n)
    (body : Dense.Classified p s) : SafeSteps p s (Dense.beforeDecode s) {} n := by
  apply replay_bridge.2.1 p s n ran
  intro st op count m mem k ws pkt
  obtain ⟨room,access⟩ := body st op count m mem
  refine ⟨Dense.destination p.toLayout s st op,Dense.world,dense_allocated profile room,?_⟩
  exact Dense.covered (fun _ _ _ w => ⟨w.1,Or.inl w⟩) (access k ws pkt)

/-- For the final grid only padding needs to be heap-silent. The active
lane may reuse and overwrite its own bytes any number of times. -/
theorem dense_decoder_publication {b : Replay.Batch} {h m n} (order : b.order = List.range 32)
    (ran : Replay.serial b h b.order m = .ok n)
    (body : Dense.Accesses b h m (fun i _ _ => i = 0) (fun i _ _ => i = 0)) :
    Result b h single m n := by
  exact replay_bridge.2.2 b h m n order (Dense.covered (fun _ _ _ w => w) body) ran

#print axioms dense_publication
#print axioms dense_decoder_publication
end ExpLUT
