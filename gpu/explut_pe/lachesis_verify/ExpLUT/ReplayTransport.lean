import ExpLUT.ReplaySeparation
import Std.Data.HashMap.Lemmas

namespace ExpLUTReplay.Transfer

/-- Observe the concrete overlay at every heap and named byte location. -/
abbrev Sparse (K : Type) [BEq K] [Hashable K] := Std.HashMap K (Fin 256)

def Rep {K : Type} [BEq K] [Hashable K] (key : Loc → K) (m : Sparse K) : Bytes :=
  fun x => m[key x]?

def HashLaws : Prop :=
  ∀ (K : Type) [BEq K] [Hashable K] [LawfulBEq K] (key : Loc → K),
    Function.Injective key → ∀ m : Sparse K,
    (∀ x v, Rep key (m.insert (key x) v) =
      fun y => if y = x then some v else Rep key m y) ∧
    (∀ f : K → Bool, (∀ k j, f (key (.heap k j)) = true) →
      (∀ v p j, f (key (.byte v p j)) = false) →
      Rep key (m.filter (fun k _ => f k)) = heapOnly (Rep key m))

/-- Fold simulation is valid also on failure, including the first rejected read. -/
def FoldLaw : Prop := ∀ (M X Y : Type) (rep : M → Bytes) (enc : X → Y)
    (op : M → Y → Option M) (act : Bytes → X → Option Bytes) (xs : List X),
    (∀ x ∈ xs, ∀ m, (op m (enc x)).map rep = act (rep m) x) →
    ∀ m, ((xs.map enc).foldlM op m).map rep = xs.foldlM act (rep m)

/-- A lane control certificate can bind registers, an actual Run and its final
frame. Its argument includes the explicit exit. No assumption of uniqueness
of control paths or read observations is needed. -/
structure Machine (M : Type) where
  grid : Nat
  dim : Nat
  order : List Nat
  initial : Bytes
  rep : M → Bytes
  wait : M → M
  control : Nat → List StepOut → Prop
  commit : M → List StepOut → Option M
  write : Nat → Loc → Prop
  touch : Nat → Loc → Prop

variable {M : Type}

def Fits (a : Machine M) (i : Nat) (ss : List StepOut) :=
  ∀ e ∈ ss.flatMap (fun s => s.own.flatten),
    (∀ l ∈ e.writes, a.write i l) ∧ (∀ l ∈ e.locs, a.touch i l)

def cert (a : Machine M) (i : Nat) (ss : List StepOut) := a.control i ss ∧ Fits a i ss

structure Refines (a : Machine M) : Prop where
  wait : ∀ m, a.rep (a.wait m) = heapOnly (a.rep m)
  commit : ∀ i ss, a.control i ss → ∀ m,
    (a.commit m ss).map a.rep = ss.foldlM (publish a.initial) (a.rep m)
  exclude : ∀ i j l, i ≠ j → a.write i l → ¬ a.touch j l

abbrev Trace := Nat → List StepOut

def batch (a : Machine M) (t : Trace) : Batch :=
  ⟨a.grid,a.dim,a.order,a.initial,t,cert a⟩

/-- Existential traces per occurrence, with a concrete carrier throughout. -/
inductive Source (a : Machine M) : List Nat → M → M → Prop
  | wait (m) : Source a [] m (a.wait m)
  | next {i is m n u} (rs : List StepOut) :
      i < a.grid * a.dim → cert a i (rs ++ [done]) →
      a.commit m (rs ++ [done]) = some n → Source a is n u → Source a (i :: is) m u

def Transport : Prop := ∀ (M : Type) (a : Machine M), Refines a → a.order.Nodup →
  ∀ m n, Source a a.order m n → ∃ t : Trace,
    let b := batch a t
    Published b a.order (a.rep m) (a.rep n) ∧ Separated (serial b a.order) ∧
    (∀ order, a.order.Perm order → ∃ u, Source a order m u ∧ a.rep u = a.rep n) ∧
    (∀ ys, Weave (serial b a.order) ys → Interleaved b ys (a.rep m) (a.rep n))

end ExpLUTReplay.Transfer

open ExpLUTReplay.Transfer

def ExpLUTReplayTransport : Prop := HashLaws ∧ FoldLaw ∧ Transport

open ExpLUTReplay ExpLUTReplay.Transfer

namespace ReplayTransportProof

private theorem hashes : HashLaws := by
  intro K _ _ _ key inj m
  constructor
  · intro x v
    funext y
    by_cases h : y = x
    · subst y
      simp [Rep]
    · have hn : key x ≠ key y := fun e => h (inj e.symm)
      unfold Rep
      rw [Std.HashMap.getElem?_insert, ite_eq_right (fun e => hn (eq_of_beq e)), ite_eq_right h]
  · intro f yes no
    funext l
    unfold Rep
    rw [Std.HashMap.getElem?_filter']
    cases l <;> simp [heapOnly, yes, no, Option.filter] <;> split <;> first | rfl | symm; assumption

private theorem folds : FoldLaw := by
  intro M X Y rep enc op act xs sim m
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons,
        ← sim x List.mem_cons_self m]
    cases h : op m (enc x) with
    | none => rfl
    | some u => exact ih (fun y hy => sim y (List.mem_cons_of_mem _ hy)) u

variable {M : Type} {a : Machine M}

private theorem chooseTrace (law : Refines a) {is m n}
    (src : Source a is m n) (nd : is.Nodup) :
    ∃ t : Trace, ∀ u : Trace, (∀ i ∈ is, u i = t i) →
      Published (batch a u) is (a.rep m) (a.rep n) := by
  induction src with
  | wait m =>
    refine ⟨fun _ => [], fun u _ => ?_⟩
    rw [law.wait]
    exact .wait _
  | @next i is m n z rs hi ok mem _ ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨t,h⟩ := ih tail
    refine ⟨fun j => if j = i then rs else t j, fun u eq => ?_⟩
    have ui : u i = rs := by simpa using eq i List.mem_cons_self
    refine .next hi ?_ (h u ?_)
    · change cert a i (u i ++ [done]) ∧
        (u i ++ [done]).foldlM (publish a.initial) (a.rep m) = some (a.rep n)
      rw [ui, ← law.commit i _ ok.1 m, mem]
      exact ⟨ok,rfl⟩
    · intro j hj
      have ne : j ≠ i := by rintro rfl; exact fresh hj
      simpa [ne] using eq j (List.mem_cons_of_mem i hj)

private theorem retrieve (law : Refines a) (t : Trace) {is x y}
    (pub : Published (batch a t) is x y) :
    ∀ m, a.rep m = x → ∃ n, Source a is m n ∧ a.rep n = y := by
  induction pub with
  | wait x =>
    intro m eq
    exact ⟨_, .wait _, by rw [law.wait,eq]⟩
  | @next i is x y z hi ok _ ih =>
    intro m eq
    obtain ⟨hc,mem⟩ := ok
    change cert a i (t i ++ [done]) at hc
    change (t i ++ [done]).foldlM (publish a.initial) x = some y at mem
    rw [← eq, ← law.commit i _ hc.1 m] at mem
    cases h : a.commit m (t i ++ [done]) with
    | none => simp [h] at mem
    | some u =>
      have hm : a.rep u = y := by simpa [h] using mem
      obtain ⟨n,src,en⟩ := ih u hm
      exact ⟨n,.next (t i) hi hc h src,en⟩

private theorem fitsPackets (t : Trace) {is x y} (pub : Published (batch a t) is x y)
    (p : Packet) (hp : p ∈ serial (batch a t) is) :
    (∀ l ∈ p.op.writes, a.write p.lane l) ∧ (∀ l ∈ p.op.locs, a.touch p.lane l) := by
  induction pub with
  | wait => simp [serial] at hp
  | @next i is m n u _ ok _ ih =>
    rw [serial, List.flatMap_cons, List.mem_append] at hp
    rcases hp with here | later
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp here
      exact ok.1.2 e he
    · exact ih later

private theorem transfer (sep : ExpLUTReplaySeparation) : Transport := by
  intro M a law nd m n src
  obtain ⟨t,h⟩ := chooseTrace law src nd
  have pub := h t (fun _ _ => rfl)
  have safe : Separated (serial (batch a t) a.order) := by
    intro p hp q hq ne l w r
    exact law.exclude _ _ _ ne ((fitsPackets t pub p hp).1 l w) ((fitsPackets t pub q hq).2 l r)
  refine ⟨t, pub, safe, ?_, ?_⟩
  · intro order perm
    have reorder := (sep.2.2.2.1 _ _ _ (order,serial (batch a t) a.order)
      pub ⟨safe,perm,fun _ => rfl⟩).1
    exact retrieve law t reorder m rfl
  · intro ys weave
    exact (sep.2.2.2.1 _ _ _ (a.order,ys) pub ⟨safe,List.Perm.refl _,weave⟩).2

end ReplayTransportProof

open ReplayTransportProof

namespace ExpLUT

theorem replay_transport : ExpLUTReplayTransport := by
  have sep := replay_separation
  exact ⟨hashes,folds,transfer sep⟩

#print axioms replay_transport

open ExpLUTReplay ExpLUTReplay.Transfer

/-- Recover a concrete publication from any representative of the initial
byte map. The result may have a different internal hash table layout. -/
theorem replay_recover {M : Type} {a : Machine M} (law : Refines a) (t : Trace)
    {is x y} (pub : Published (batch a t) is x y) (m : M) (eq : a.rep m = x) :
    ∃ n, Source a is m n ∧ a.rep n = y :=
  retrieve law t pub m eq

#print axioms replay_recover
end ExpLUT
