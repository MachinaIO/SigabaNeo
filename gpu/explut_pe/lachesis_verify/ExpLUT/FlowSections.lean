import ExpLUT.FlowAvailability

/-! Contiguous vector spans with bytewise coverage and exact load and store event checks. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open LachesisReplayLink

/-- Row-major vector access. This characterizes every byte, even for
unaligned individual addresses within an aligned vector element. -/
def blocks (loc : Nat → Loc) (k n : Nat) : List Word :=
  (List.range n).map fun i => (List.range k).map fun j => loc (i*k+j)

variable {k n a : Nat} {loc : Nat → Loc} {x : Loc} {ls : List Word} {l : Word}
    {e : E} {sp : Win}

theorem offset_lt {i j : Nat} (hi : i < n) (hj : j < k) : i*k+j < k*n := by
  have := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul,Nat.mul_comm n] at this
  omega

theorem blocks_inside (hl : l ∈ blocks loc k n) (hx : x ∈ l) :
    ∃ d < k*n, x = loc d := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,offset_lt (List.mem_range.mp hi) (List.mem_range.mp hj),rfl⟩

theorem blocks_present (loc : Nat → Loc) {d : Nat} (hd : d < k*n) :
    ∃ l ∈ blocks loc k n, loc d ∈ l := by
  have hi := Nat.div_lt_of_lt_mul hd
  have hp : k ≠ 0 := by rintro rfl; simp at hd
  refine ⟨_,List.mem_map.mpr ⟨d/k,List.mem_range.mpr hi,rfl⟩,?_⟩
  refine List.mem_map.mpr ⟨d%k,List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

theorem map_block {α β : Type} {f : α → Option β} {g : α → β} {xs : List α}
    (ok : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ok x List.mem_cons_self,ih (fun _ h => ok _ (List.mem_cons_of_mem x h))]
    rfl

theorem block_at (first : (e.locate sp (k*n) a).isSome)
    (next : ∀ d < k*n, e.locate sp 1 (a+d) = some (loc d)) :
    e.elems sp k n a = some (blocks loc k n) := by
  rw [Env.elems]
  simp only [first,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some]
  unfold blocks
  apply map_block
  intro i hi
  apply map_block
  intro j hj
  rw [Nat.add_assoc]
  exact next _ (offset_lt (List.mem_range.mp hi) (List.mem_range.mp hj))

variable {h : Heap} {d i : Nat} {w r : Nat → Nat → Bool} {init : Init}
    {m : Bytes} {cs : Reads}

theorem accept_reads (ok : ∀ l ∈ ls, ∀ x ∈ l, Dense.checkLoad h d i r x)
    (got : ls.mapM (pull init m) = some cs) :
    Accepts (Dense.checkEvent h d i w r) (readLog ls cs) := by
  induction ls generalizing cs with
  | nil => simp [Accepts,readLog]
  | cons l ls ih =>
    cases h₁ : pull init m l <;> cases h₂ : ls.mapM (pull init m) <;>
      simp [h₁,h₂] at got
    subst cs
    have tail := ih (fun _ ht => ok _ (List.mem_cons_of_mem _ ht)) h₂
    unfold pull at h₁
    cases hg : readLE init m l <;> simp [hg] at h₁
    subst_vars
    simpa [Accepts,readLog,Dense.checkEvent] using
      And.intro (List.all_eq_true.mpr (ok l List.mem_cons_self)) tail

theorem accept_stores (k : Nat) (vs : List Nat)
    (ok : ∀ l ∈ ls, ∀ x ∈ l, Dense.checkByte h d i w x) :
    Accepts (Dense.checkEvent h d i w r) (putLog k ls vs) := by
  induction ls generalizing vs with
  | nil => simp [Accepts,putLog]
  | cons l ls ih =>
    cases vs with
    | nil => simp [Accepts,putLog]
    | cons v vs =>
      have tail := ih vs (fun _ ht => ok _ (List.mem_cons_of_mem _ ht))
      simpa [Accepts,putLog,Dense.checkEvent] using
        And.intro (List.all_eq_true.mpr (ok l List.mem_cons_self)) tail

theorem pushed (k : Nat) (init : Init) (m : Bytes) (vs : List Nat)
    (eq : vs.length = ls.length) (p : available init m x ∨ ∃ l ∈ ls, x ∈ l) :
    available init (push m ls vs k) x := by
  induction ls generalizing m vs with
  | nil => exact p.resolve_right (by simp)
  | cons l ls ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      apply ih (writeLE m l (v % 2^(8*k))) vs (Nat.succ.inj eq)
      by_cases a : available init m x ∨ x ∈ l
      · exact Or.inl (written_byte _ _ _ _ _ a)
      · obtain ⟨j,hj,q⟩ := p.resolve_left (fun h => a (Or.inl h))
        exact Or.inr ⟨j,(List.mem_cons.mp hj).resolve_left
          (fun e => a (Or.inr (e ▸ q))),q⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.offset_lt
#print axioms Flow.blocks_inside
#print axioms Flow.blocks_present
#print axioms Flow.map_block
#print axioms Flow.block_at
#print axioms Flow.accept_reads
#print axioms Flow.accept_stores
#print axioms Flow.pushed
end ExpLUT
