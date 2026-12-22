import ExpLUT.FlowLaunch

/-! Arbitrary vector widths. Initialization and alignment suffice for the emitted numeric loads and exact byte publication. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

abbrev Init := Loc → Val
abbrev Word := List Loc
abbrev Reads := List (Val × Nat)

/-- Internal byte availability, separately from address validity and the lane's footprint. -/
def Backed (init : Init) (m : Bytes) (ls : List Word) : Prop :=
  ∀ l ∈ ls, ∀ x ∈ l, ∃ v, getByte init m x = some v

def pull (init : Init) (m : Bytes) (l : Word) : Option (Val × Nat) := do
  let n ← readLE init m l
  return (.num n,n)

def readLog (ls : List Word) (cs : Reads) : StepOut Loc :=
  ⟨[(ls.zip cs).map fun (l,v,_) => .acc ⟨l,.read .weak .ret v⟩],[]⟩

def putLog (k : Nat) (ls : List Word) (vs : List Nat) : StepOut Loc :=
  ⟨[(ls.zip vs).map fun (l,x) => .acc ⟨l,.write .weak (x % 2^(8*k))⟩],[]⟩

def push (m : Bytes) (ls : List Word) (vs : List Nat) (k : Nat) :=
  (ls.zip vs).foldl (fun m x => writeLE m x.1 (x.2 % 2^(8*k))) m

variable {init : Init} {m : Bytes} {e : E} {ls : List Word} {k : Nat} {cs : Reads}

theorem byteSmall {x v} (h : getByte init m x = some v) : v < 256 := by
  unfold getByte at h
  split at h
  next b _ => cases h; exact b.isLt
  next =>
    split at h
    · split at h <;> simp_all
    · contradiction

theorem readWord {l : Word} (h : ∀ x ∈ l, ∃ v, getByte init m x = some v) :
    ∃ v, readLE init m l = some v ∧ v < 2^(8*l.length) := by
  induction l with
  | nil => exact ⟨0,rfl,by decide⟩
  | cons x xs ih =>
    obtain ⟨v,hv⟩ := h x (by simp)
    obtain ⟨w,hw,lt⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    refine ⟨v + 256*w,by simp [readLE,hv,hw],?_⟩
    have := byteSmall hv
    rw [List.length_cons,Nat.mul_succ,pow_add]
    omega

theorem map_shape {α β : Type} {f : α → Option β} {xs : List α} {ys}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    cases hx : f x <;> cases hxs : xs.mapM f <;> simp [hx,hxs] at h
    subst ys
    obtain ⟨hl,hs⟩ := ih hxs
    constructor
    · simp [hl]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨x,by simp,hx⟩
      · obtain ⟨a,hmem,he⟩ := hs _ hy
        exact ⟨a,List.mem_cons_of_mem _ hmem,he⟩

theorem elem_shape {sp n a} (h : e.elems sp k n a = some ls) :
    ls.length = n ∧ ∀ l ∈ ls, l.length = k := by
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hm⟩ := h
  obtain ⟨hl,hs⟩ := map_shape hm
  refine ⟨hl.trans List.length_range,fun l h => ?_⟩
  obtain ⟨i,_,hi⟩ := hs l h
  exact (map_shape hi).1.trans List.length_range

theorem Backed.pull {n : Nat} (h : Backed init m ls)
    (hl : ls.length = n) (hk : ∀ l ∈ ls, l.length = k) :
    ∃ cs : Reads, ls.mapM (Flow.pull init m) = some cs ∧
      (ls.length = cs.length ∧ ∀ c ∈ cs, c.1 = .num c.2) ∧
      (cs.length = n ∧ ∀ c ∈ cs, Loaded k c.1 c.2) := by
  subst n
  induction ls with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons l ls ih =>
    obtain ⟨x,hx,b⟩ := readWord (h l (by simp))
    rw [hk l (by simp)] at b
    obtain ⟨cs,hcs,⟨len,num⟩,_,ld⟩ :=
      ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)) (fun a ha => hk _ (List.mem_cons_of_mem _ ha))
    have hp : Flow.pull init m l = some (.num x,x) := by simp [Flow.pull,hx]
    refine ⟨(.num x,x)::cs,by simp [hp,hcs],⟨by simp [len],?_⟩,by simp [len],?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hh
      · rfl
      · exact num _ hh
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hh
      · exact (Nat.mod_eq_of_lt b).symm
      · exact ld _ hh

theorem publish_load (h : ls.mapM (pull init m) = some cs) :
    publish init m (readLog ls cs) = some m := by
  induction ls generalizing cs with
  | nil => rfl
  | cons l ls ih =>
    cases hr : readLE init m l with
    | none =>
      have hp : pull init m l = none := by simp [pull,hr]
      simp [hp] at h
    | some v =>
      have hp : pull init m l = some (.num v,v) := by simp [pull,hr]
      cases ht : ls.mapM (pull init m) <;> simp [hp,ht] at h
      subst cs
      simpa [publish,readLog,event,hr] using ih ht

theorem publish_store (init : Init) (m : Bytes) (k : Nat) (ls : List Word) (vs : List Nat) :
    publish init m (putLog k ls vs) = some (push m ls vs k) := by
  induction ls generalizing vs m with
  | nil => rfl
  | cons l ls ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simpa [publish,putLog,event,push] using ih (writeLE m l (v % 2^(8*k))) vs

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.byteSmall
#print axioms Flow.readWord
#print axioms Flow.map_shape
#print axioms Flow.elem_shape
#print axioms Flow.Backed.pull
#print axioms Flow.publish_load
#print axioms Flow.publish_store
end ExpLUT
