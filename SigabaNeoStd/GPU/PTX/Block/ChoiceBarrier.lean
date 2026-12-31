import SigabaNeoStd.GPU.PTX.Block.Choice

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Lanes with finite choices that meet at a CTA barrier. Each lane
ends in one of finitely many local states, so an ordinary phase may follow
the barrier. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- A path ends in one of finitely many local states. Each choice has a continuation
for every admitted local result. -/
theorem Path.finite {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N : Mem}
    {H : Thread → Prop} {s : Thread} (h : Path P t R M N H s W) :
    ∃ F : Thread → Prop, Set.Finite {z | F z} ∧ (∀ z, F z → H z) ∧
      Path P t R M N F s W := by
  classical
  induction h with
  | @done s finish =>
    refine ⟨(· = s),Set.finite_singleton s,?_,.done rfl⟩
    rintro _ rfl
    exact finish
  | segment lane _ ih =>
    obtain ⟨F,fin,sub,path⟩ := ih
    exact ⟨F,fin,sub,.segment lane path⟩
  | @choose s d n Q U act _ ih =>
    choose E fin sub path using ih
    let G (y : Fin n) (z : Thread) : Prop :=
      ∃ h : Q y.val, E y.val h z
    refine ⟨fun z => ∃ y, G y z,?_,?_,?_⟩
    · have eq : {z | ∃ y, G y z} = ⋃ y, {z | G y z} := by
        ext z
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      rw [eq]
      refine Set.finite_iUnion fun y => ?_
      by_cases h : Q y.val
      · exact (fin y.val h).subset fun z ⟨_,hz⟩ => hz
      · exact Set.finite_empty.subset fun z ⟨h',_⟩ => (h h').elim
    · rintro z ⟨y,h,hz⟩
      exact sub y.val h z hz
    · exact .choose act fun y hy =>
        (path y hy).map fun z hz => ⟨⟨y,act.small _ hy⟩,hy,hz⟩

end PtxSym.Block.Choice

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Choice

/-- Independent lanes of one block with finite choices, up to their
common CTA barrier. Each lane ends in one of finitely many local states
inside its postcondition. -/
theorem Choice.prefix {T : Type} [Fintype T] {P : Machine T} {g : T → Prop}
    {S R W : Loc → Prop} {wr : T → Loc → Prop} {x : State T} {N : Mem}
    {H : T → Thread → Prop} {C : List PInstr}
    (all : ∀ t, g t → Path P t S x.mem N (H t) (x.thread t) (wr t))
    (sub : ∀ l, S l → R l)
    (output : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t, g t → ∀ l, wr t l → ¬S l)
    (unique : ∀ i j, g i → g j → ∀ l, wr i l → wr j l → i = j)
    (idle : ∀ t s, g t → H t s → Waiting P 0 t s)
    (code : ∀ t, g t → (P.env t).code = C)
    (nw : noWarp C = true)
    (same : ∀ t u, g t → g u → P.cta u = P.cta t) :
    ∃ F : T → Thread → Prop, (∀ t, g t → Set.Finite {s | F t s}) ∧
      (∀ t s, g t → F t s → H t s) ∧ Run P g 2 R W x N F := by
  classical
  choose E fin inside path using fun t (ht : g t) => (all t ht).finite
  let F (t : T) (s : Thread) : Prop := ∃ ht : g t, E t ht s
  have within : ∀ t s, g t → F t s → H t s := fun t s _ ⟨ht,hs⟩ => inside t ht s hs
  refine ⟨F,fun t ht => (fin t ht).subset fun s ⟨_,hs⟩ => hs,within,?_⟩
  have parts : Partition g R W (fun (i : {t // g t}) t => t = i.val) (fun _ => S)
      (fun i => wr i.val) :=
    ⟨fun t => ⟨fun ht => ⟨⟨t,ht⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩,
     fun _ _ _ a b => Subtype.ext (a.symm.trans b),
     fun _ l => sub l,
     fun l => (output l).trans
       ⟨fun ⟨t,ht,hl⟩ => ⟨⟨t,ht⟩,hl⟩,fun ⟨i,hl⟩ => ⟨i.val,i.property,hl⟩⟩,
     fun i j l hi hj => Subtype.ext (unique _ _ i.property j.property l hi
       (hj.resolve_left (free _ i.property l hi)))⟩
  have local' : Run P g 0 R W x N F :=
    Run.parallel parts (fun t s ht hs => idle t s ht (within t s ht hs)) fun i =>
      Path.run (H := F) ((path i.val i.property).map fun _ hz => ⟨i.property,hz⟩)
        (free i.val i.property)
  refine local'.lift (by decide) ?_
  intro t sc ht _ _ s hs u hu
  exact noWarp.part (code t ht) nw hs (same t u ht hu)

end PtxSym.Block
