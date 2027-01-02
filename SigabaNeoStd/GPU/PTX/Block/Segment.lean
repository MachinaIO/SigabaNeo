import SigabaNeoStd.GPU.PTX.Block.Independent

/-!
# Composition of traces with private, reusable memory

A segment may write the same byte many times and read its own writes.
The interleaving rule protects exactly its current reads and writes.
The final frame includes every untouched byte of every resident buffer.
-/

namespace PtxSym.Block

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {g : T → Prop} {r : ℕ}
  {R W U : Loc → Prop} {x y : State T} {M N L : Mem} {s z v : Thread}

theorem Spec.keep (h : Spec P g r R U x y) (sub : ∀ l, U l → W l)
    (read : ∀ l, W l → R l) (outside : ∀ l, W l → ¬U l → x.mem l = y.mem l) :
    Spec P g r R W x y := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun a ha => ?_⟩
  let F := fun b : State T => ∀ l, W l → ¬U l → y.mem l = b.mem l
  have start : F a := fun l h n => (outside l h n).symm.trans (ha.bytes _ (read _ h))
  have go := (run a ha).protect (S := R) (U := W) start (fun _ => id) sub
    (fun _ _ eq inv l hl hn => (inv l hl hn).trans (eq.bytes _ (.inr hl)))
    (fun _ _ _ eq inv l hl hn => (inv l hl hn).trans (eq.1.bytes _ hn))
  apply go.map
  rintro b ⟨post,frame⟩
  exact ⟨post.threads,fun l hl => (em (U l)).elim (post.bytes l) (frame _ hl)⟩

/-- One lane's segment. `R` is its complete read footprint, `W` its
allowed writes. Its actual writes form a possibly smaller set. -/
def Segment (P : Machine T) (t : T) (R W : Loc → Prop) (M : Mem) (s : Thread)
    (N : Mem) (z : Thread) : Prop :=
  ∃ U : Loc → Prop, Lane P t R M N s z U ∧ (∀ l, U l → W l) ∧ (∀ l, ¬U l → M l = N l)

namespace Segment

theorem plain (step : Lane P t R M M s z blank) : Segment P t R W M s M z :=
  ⟨_,step,fun _ hn => hn.elim,fun _ _ => rfl⟩

theorem refl : Segment P t R W M s M s := plain (.nil _)

theorem write (step : Lane P t R M N s z U) (sub : ∀ l, U l → W l)
    (frame : ∀ l, ¬U l → M l = N l) : Segment P t R W M s N z :=
  ⟨_,step,sub,frame⟩

theorem trans (h : Segment P t R W M s N z) (k : Segment P t R W N z L v) :
    Segment P t R W M s L v := by
  obtain ⟨A,h,hsub,hf⟩ := h
  obtain ⟨B,k,ksub,kf⟩ := k
  have run := Spec.seq h k (fun l _ => hf l) (fun l _ => kf l)
  exact ⟨_,run.inputs (fun _ => or_self_iff.mp),
    fun l h => h.elim (hsub _) (ksub _),
    fun l h => (hf l (mt Or.inl h)).trans (kf l (mt Or.inr h))⟩

theorem toLane (h : Segment P t R W M s N z) (sub : ∀ l, W l → R l) :
    Lane P t R M N s z W := by
  obtain ⟨U,run,hu,hf⟩ := h
  exact Spec.keep run hu sub (fun l _ => hf l)

theorem frame (h : Segment P t R W M s N z) (l : Loc) (outside : ¬W l) : M l = N l := by
  obtain ⟨U,_,sub,hf⟩ := h
  exact hf _ (mt (sub _) outside)

theorem exit (h : s.fault = false) (i : (P.env t).code[s.pc]? = some (none,.exit)) :
    Segment P t R W M s M {s with pc := (P.env t).code.length} :=
  plain (Lane.exit h i)

end Segment

/-- The proof of a whole launch determines the entire memory, even where
there are gaps between output slices. -/
theorem Spec.terminal {n : ℕ} (h : Spec P (fun _ => True) 2 R W (initial P) y)
    (writes : ∀ l, W l → writable P n l) (done : Ended P y)
    (frame : ∀ l, ¬W l → y.mem l = P.init l) :
    Total P n (fun z => Ended P z ∧ z.mem = y.mem) (initial P) := by
  obtain ⟨k,go⟩ := h
  let F := fun u : State T => ∀ l, ¬W l → y.mem l = u.mem l
  have start : F (initial P) := frame
  have run := (go _ (.refl _)).protect (S := fun _ => True) (U := writable P n) start
    (fun _ _ => trivial) writes
    (fun _ _ eq inv l hn => (inv l hn).trans (eq.bytes l (.inl trivial)))
    (fun _ _ _ eq inv l hn => (inv l hn).trans (eq.1.bytes l hn))
  apply Rule.Runs.total (k := k)
  apply run.map
  rintro z ⟨hz,frame⟩
  refine ⟨fun t => ?_,funext fun l => ((em (W l)).elim (hz.bytes l) (frame l)).symm⟩
  rw [← hz.threads t trivial]
  exact done t

theorem Total.mono {n : ℕ} {F G : State T → Prop}
    (h : Total P n F x) (post : ∀ z, F z → G z) : Total P n G x := by
  induction h with
  | done finish => exact .done (post _ finish)
  | more enabled safe _ ih => exact .more enabled safe ih

/-- Independent lanes may each own an in-place slice. They need neither a
common path length nor a common exit PC inside the entry. -/
theorem Segment.grid [Fintype T] {n : ℕ} {C : List PInstr} {read write : T → Loc → Prop}
    (code : ∀ t, (P.env t).code = C) (free : independent C)
    (runs : ∀ t, ∃ m s, Segment P t (read t) (write t) P.init (P.env t).start m s ∧
      (s.pc = C.length ∧ s.fault = false) ∧ (∀ l, write t l → m l = N l))
    (owned : ∀ t l, write t l → read t l)
    (disjoint : ∀ t u l, write t l → read u l → t = u)
    (writes : ∀ t l, write t l → writable P n l)
    (frame : ∀ l, (∀ t, ¬write t l) → N l = P.init l) :
    Total P n (fun x => Ended P x ∧ x.mem = N) (initial P) := by
  choose m s go stop result using runs
  let W l := ∃ t, write t l
  let out : State T := ⟨s,N⟩
  have end' : Ended P out := fun t => ⟨(stop t).1.trans (congrArg List.length (code t)).symm,
    (stop t).2⟩
  have parts : Partition (fun _ => True) (fun _ => True) W (fun i t => t = i) read write :=
    { cover := fun t => ⟨fun _ => ⟨t,rfl⟩,fun _ => trivial⟩
      unique := fun _ _ _ a b => a.symm.trans b
      input := fun _ _ _ => trivial
      output := fun _ => Iff.rfl
      conflict := fun t u l w ru => disjoint t u l w (ru.elim id (owned u l)) }
  have spec : Spec P (fun _ => True) 0 (fun _ => True) W (initial P) out :=
    Spec.parallel parts
      (fun t => ((go t).toLane (owned t)).toSpec rfl rfl (fun _ _ => rfl)
        (fun l h => (result t l h).symm))
      (fun t _ => .inl (end' t).1)
  exact (spec.independent code free).terminal (fun _ ⟨t,w⟩ => writes t _ w)
    end' (fun l h => frame l (fun t ht => h ⟨t,ht⟩))

end PtxSym.Block
