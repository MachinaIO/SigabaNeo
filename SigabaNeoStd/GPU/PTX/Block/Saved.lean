import SigabaNeoStd.GPU.PTX.Block.TransferPath

/-! # Register preservation across an inlined routine

The source and target points list the operands and results. Registers below
the first temporary are implicit and can still be read by the caller. -/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1800000

def Kept (b : ℕ) (s z : Thread) :=
  ∀ r < b, ∀ x, s.regs r = some x → z.regs r = some x

variable {T : Type} {P : Machine T} {t : T} {s v z u : Thread} {R W : Loc → Prop}
  {b pc : ℕ} {rs : Bindings} {e : Env Reg Loc} {M N : Mem} {C : List PInstr}

theorem Kept.trans (h : Kept b s v) (k : Kept b v z) : Kept b s z :=
  fun r hr x w => k r hr x (h r hr x w)

theorem Kept.step (h : Kept b s v) {d : Reg} (ok : b ≤ d) (n : ℕ) : Kept b s (v.set d n) := by
  intro r hr x hw
  simp [TState.set,show r ≠ d by omega,h r hr x hw]

theorem Kept.unpack (h : Kept b s v) (w : ℕ) (ds : List Reg)
    (ok : ds.all (b ≤ ·) = true) (x : ℕ) : Kept b s (unpack v w ds x) := by
  unfold Scalar.unpack
  have all : ∀ p ∈ ds.zipIdx, b ≤ p.1 := by
    intro p hp
    rw [List.fst_eq_of_mem_zipIdx hp]
    exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.getElem_mem ..))
  generalize ds.zipIdx = parts at *
  induction parts generalizing v with
  | nil => exact h
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih (h.step (all _ List.mem_cons_self) _) (fun _ a => all _ (List.mem_cons_of_mem _ a))

theorem Kept.vector (h : Kept b s v) (ds : List Reg)
    (ok : ds.all (b ≤ ·) = true) (xs : List (Val × ℕ)) : Kept b s (putRegs v ds xs) := by
  unfold putRegs
  have all : ∀ p ∈ ds.zip xs, b ≤ p.1 := by
    rintro ⟨d,y⟩ hp
    exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.of_mem_zip hp).1)
  generalize ds.zip xs = parts at *
  induction parts generalizing v with
  | nil => exact h
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih (h.step (all _ List.mem_cons_self) _) (fun _ a => all _ (List.mem_cons_of_mem _ a))

def overlay (b : ℕ) (s v : Thread) : Thread :=
  {v with regs := fun i => if i < b then s.regs i else v.regs i}

theorem Live.overlay (h : Live s v) (b : ℕ) : Live s (Scalar.overlay b s v) :=
  ⟨h.pc,h.safe,fun i x p => by
    change (if i < b then s.regs i else v.regs i) = some x at p
    split at p
    · exact p
    · exact h.reg _ _ p⟩

namespace Kept

def high (b : ℕ) : PInstr → Bool
  | (none,.alu _ d _) => decide (b ≤ d)
  | (none,.unpack _ ds _) | (none,.ld .weak _ _ ds _) => ds.all (b ≤ ·)
  | (none,.st .weak _ _ _ _) => true
  | _ => false

theorem line_next {i : PInstr} {a : List Access} {k q : Cont}
    (h : Kept b s v) (ok : high b i = true) (work : line e R W k i a M v)
    (rest : ∀ a m u, Kept b s u → k a m u → q a m u) : line e R W q i a M v := by
  unfold line at work ⊢
  split at work <;> try contradiction
  · obtain ⟨x,hx,op,next⟩ := work.out
    rw [hx,need]
    exact ⟨op,rest _ _ _ (h.step (of_decide_eq_true ok) _) next⟩
  · obtain ⟨x,hx,next⟩ := work.out
    rw [hx,need]
    exact rest _ _ _ (h.unpack _ _ ok _) next
  · obtain ⟨x,hx,read,next⟩ := work.out
    rw [hx,need]
    exact ⟨read,rest _ _ _ (h.step (by simpa [high] using ok) _) next⟩
  · obtain ⟨x,hx,len,read,next⟩ := work.out
    rw [hx,need]
    exact ⟨len,read,rest _ _ _ (h.vector _ ok _) next⟩
  · obtain ⟨x,hx,k⟩ := work.out
    obtain ⟨y,hy,wr,next⟩ := k.out
    rw [hx,need,hy,need]
    exact ⟨wr,rest _ _ _ h next⟩
  · obtain ⟨x,hx,k⟩ := work.out
    obtain ⟨ys,hy,lim,wr,next⟩ := k.out
    rw [hx,need,hy,need]
    exact ⟨lim,wr,rest _ _ _ h next⟩

theorem check_next {ops : List PInstr} {a : List Access} {k q : Post}
    (h : Kept b s v) (ok : ops.all (high b) = true) (work : check e R W k ops a M v)
    (rest : ∀ m u, Kept b s u → k m u → q m u) : check e R W q ops a M v := by
  induction ops generalizing M v a with
  | nil =>
    cases a
    · exact rest _ _ h work
    · exact False.elim work
  | cons i ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact line_next h ok.1 work fun _ _ _ h more => ih h ok.2 more

def guards (b : ℕ) (e : Env Reg Loc) (C : List PInstr) (R : Loc → Prop) (post : Post) :
    Route → Post
  | .stop => post
  | .block n a k => fun m v =>
    let ops := (C.drop v.pc).take n
    ops.all (high b) = true ∧ check e R blank (guards b e C R post k) ops a m v
  | .branch yes k => fun m v => match C[v.pc]? with
    | some (g,.bra dst) => g.eval e v = some yes ∧ guards b e C R post k m (jump v yes dst)
    | _ => False
  | .exit => fun m v => C[v.pc]? = some (none,.exit) ∧ post m {v with pc := C.length}

theorem guards_next {path : Route} {k q : Post} (h : Kept b s v)
    (work : guards b e C R k path M v)
    (rest : ∀ m u, Kept b s u → k m u → q m u) : follow e C R blank q path M v := by
  induction path generalizing M v with
  | stop => exact rest _ _ h work
  | block _ _ _ ih =>
    exact check_next h work.1 work.2 (fun _ _ hv w => ih hv w)
  | branch yes _ ih =>
    rw [guards] at work
    rw [follow]
    split at work
    · rename_i g dst eq
      rw [eq]
      exact ⟨work.1,ih (v:=jump v yes dst) (by cases yes <;> exact h) work.2⟩
    · contradiction
  | exit => exact ⟨work.1,rest _ _ h work.2⟩

def path (b : ℕ) (e : Env Reg Loc) (C : List PInstr) (M N : Mem) (post : Thread → Prop) :
    TransferPath → (Loc → Prop) → Thread → Prop
  | .stop, _, v => post v
  | .read code k, R, v =>
    guards b e C R (fun m y => m = M ∧ path b e C M N post k R y) code M v
  | .send u more k, R, v => match C[v.pc]? with
    | some (none,.st .weak sp w x [y]) =>
      need (v.val e x) fun addr => need (v.val e y) fun val =>
        Store e N sp w addr val u ∧
        (if more then ∀ l, u l → ¬R l else True) ∧
        path b e C M N post k (if more then R else blank) v.adv
    | _ => False

theorem protect {p : TransferPath} {k : Thread → Prop} (h : Kept b s v)
    (work : path b e C M N k p R v) :
    p.check e C M N (fun z => k z ∧ Kept b s z) R v := by
  induction p generalizing R v with
  | stop => exact ⟨work,h⟩
  | read _ _ ih =>
    exact guards_next h work fun _ _ hv w => ⟨w.1,ih hv w.2⟩
  | send _ _ _ ih =>
    rw [path] at work
    rw [TransferPath.check]
    split at work
    · rename_i sp w x y eq
      obtain ⟨a,ha,k⟩ := work.out
      obtain ⟨b,hb,st,free,next⟩ := k.out
      rw [eq]
      simp only [ha,hb,need]
      exact ⟨st,free,ih (v:=v.adv) h next⟩
    · contradiction
end Kept

def Preserves (P : Machine T) (t : T) (b : ℕ) (R W : Loc → Prop) (M N : Mem)
    (v z : Thread) :=
  ∀ s, Live s v → ∃ u, Lane P t R M N s u W ∧ Live u z ∧ Kept b s u

theorem preserves {path : TransferPath} (code : (P.env t).code = C)
    (out : ∀ l, path.writes l ↔ W l)
    (work : ∀ s, Kept.path b (P.env t) C M N (fun y => y.pc = pc ∧ holds y rs) path R
      (overlay b s v)) :
    Preserves P t b R W M N v (point pc rs) := by
  obtain rfl := funext fun l => propext (out l)
  intro s live
  have kept : Kept b s (overlay b s v) :=
    fun r hr x hx => by simp [overlay,hr,hx]
  obtain ⟨a,_,go,h,⟨eq,r⟩,low⟩ := TransferPath.sound (live.overlay b) code (kept.protect (work s))
  exact ⟨a,go,h.cut eq r,fun i hi x hx => h.reg _ _ (low i hi x hx)⟩

variable {S U V : Loc → Prop} {L : Mem}

namespace Preserves

theorem cast (h : Preserves P t b R W M N v z) (eq : ∀ l, W l ↔ U l) :
    Preserves P t b R U M N v z :=
  (funext fun l => propext (eq l)) ▸ h

theorem read (h : Preserves P t b R W M N v z) (sub : ∀ l, R l → S l) :
    Preserves P t b S W M N v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  exact ⟨_,l.read sub,a,q⟩

theorem before (h : Preserves P t b R blank M N v u) (k : Preserves P t b R W M N u z) :
    Preserves P t b R W M N v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  obtain ⟨_,l',a',q'⟩ := k _ a
  exact ⟨_,l.before l',a',q.trans q'⟩

theorem after (h : Preserves P t b R W M N v u) (k : Preserves P t b blank blank M N u z) :
    Preserves P t b R W M N v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  obtain ⟨_,l',a',q'⟩ := k _ a
  exact ⟨_,l.pureEnd l',a',q.trans q'⟩

theorem append (h : Preserves P t b R W M N v u) (k : Preserves P t b S U M N u z)
    (sub : ∀ l, S l → R l) (free : ∀ l, W l → ¬S l) :
    Preserves P t b R (fun l => W l ∨ U l) M N v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  obtain ⟨_,l',a',q'⟩ := k _ a
  exact ⟨_,l.follow l' sub free,a',q.trans q'⟩

theorem seq (h : Preserves P t b R W M N v u) (k : Preserves P t b S U N L u z)
    (invariant : ∀ l, S l → ¬W l → M l = N l)
    (kept : ∀ l, W l → ¬U l → N l = L l) :
    Preserves P t b (fun l => R l ∨ S l) (fun l => W l ∨ U l) M L v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  obtain ⟨_,l',a',q'⟩ := k _ a
  exact ⟨_,Spec.seq l l' invariant kept,a',q.trans q'⟩

theorem reframe (h : Preserves P t b R W M N v z) (add : ∀ l, W l → U l)
    (owned : ∀ l, U l → R l) (eq : ∀ l, U l → ¬W l → M l = N l) :
    Preserves P t b R U M N v z := by
  intro s live
  obtain ⟨_,l,a,q⟩ := h _ live
  exact ⟨_,Spec.keep l add owned eq,a,q⟩

end Preserves

end PtxSym.Block.Scalar
