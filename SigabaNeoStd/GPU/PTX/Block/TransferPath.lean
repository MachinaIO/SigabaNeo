import SigabaNeoStd.GPU.PTX.Block.Stride

/-! # Scalar traces that write a common output image

The input image supplies every load. A store checks the bytes of the output
image directly. Before any further load the previously written locations
must be disjoint from its read set. A suffix with no loads can thus update
the original input in place. -/

namespace PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

inductive TransferPath
  | stop
  | read (code : Route) (next : TransferPath)
  | send (cells : Loc → Prop) (moreReads : Bool) (next : TransferPath)

namespace TransferPath

def writes : TransferPath → Loc → Prop
  | .stop => blank
  | .read _ k => k.writes
  | .send u _ k => fun l => u l ∨ k.writes l

def check (e : Env Reg Loc) (C : List PInstr) (M N : Mem) (post : Thread → Prop) :
    TransferPath → (Loc → Prop) → Thread → Prop
  | .stop, _, v => post v
  | .read code k, R, v =>
    follow e C R blank (fun m y => m = M ∧ check e C M N post k R y) code M v
  | .send u b k, R, v => match C[v.pc]? with
    | some (none,.st .weak sp w x [y]) =>
      need (v.val e x) fun addr => need (v.val e y) fun val =>
        Store e N sp w addr val u ∧
        (if b then ∀ l, u l → ¬R l else True) ∧
        check e C M N post k (if b then R else blank) v.adv
    | _ => False

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop}
  {M N : Mem} {s v : Thread} {post : Thread → Prop} {path : TransferPath} {C : List PInstr}

theorem sound (live : Live s v) (code : (P.env t).code = C)
    (work : check (P.env t) C M N post path R v) :
    ∃ z y, Lane P t R M N s z path.writes ∧ Live z y ∧ post y := by
  induction path generalizing R v s with
  | stop => exact ⟨_,_,.nil _,live,work⟩
  | read p k ih =>
    obtain ⟨_,a,q,seg,h,eq,more⟩ := follow_sound (path:=p) (R:=R) (W:=blank)
      (post:=fun m y => m = M ∧ check (P.env t) C M N post k R y) live code work
    cases eq
    obtain ⟨z,y,l,u,r⟩ := ih h more
    have first : Lane P t R M N s a blank := (seg.toLane (fun _ e => e.elim)).toSpec
      rfl rfl (fun _ _ => rfl) (fun _ e => e.elim)
    exact ⟨z,y,first.before l,u,r⟩
  | send U b k ih =>
    rw [check] at work
    split at work
    · rename_i sp w x y inst
      obtain ⟨addr,hx,h⟩ := work.out
      obtain ⟨val,hy,st,free,more⟩ := h.out
      have write : Lane P t R M N s s.adv U :=
        .store live.safe (by rw [live.pc,code,inst]) (live.src hx) (live.src hy) st
      obtain ⟨z,q,l,u,r⟩ := ih live.adv more
      refine ⟨z,q,write.follow l ?_ ?_,u,r⟩
      · cases b
        · exact fun _ x => x.elim
        · exact fun _ => id
      · cases b
        · exact fun _ _ x => x.elim
        · exact free
    · contradiction

end TransferPath

variable {T : Type} {P : Machine T} {t : T} {R W U S : Loc → Prop}
  {M N : Mem} {s z v y : Thread} {path : TransferPath} {C : List PInstr}
  {pc : ℕ} {rs : Bindings}

def Moves (P : Machine T) (t : T) (R W : Loc → Prop) (M N : Mem) (v z : Thread) :=
  ∀ s, Live s v → ∃ u, Lane P t R M N s u W ∧ Live u z

theorem moves (code : (P.env t).code = C)
    (out : ∀ l, path.writes l ↔ W l)
    (work : path.check (P.env t) C M N (fun y => y.pc = pc ∧ holds y rs) R v) :
    Moves P t R W M N v (point pc rs) := by
  obtain rfl := funext fun l => propext (out l)
  intro s live
  obtain ⟨a,_,go,h,e,r⟩ := TransferPath.sound live code work
  exact ⟨a,go,h.cut e r⟩

theorem Moves.before (h : Through P t R blank M v M y) (k : Moves P t R W M N y z) :
    Moves P t R W M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h.receive live N
  obtain ⟨u,b,hb⟩ := k _ ha
  exact ⟨u,a.before b,hb⟩

theorem Moves.pureStart (h : Through P t blank blank M v M y) (k : Moves P t R W M N y z) :
    Moves P t R W M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h.receive live N
  obtain ⟨u,b,hb⟩ := k _ ha
  exact ⟨u,(a.read (R:=blank) (S:=R) (fun _ w => w.elim)).before b,hb⟩

theorem Moves.after (h : Moves P t R W M N v y) (k : Through P t blank blank M y M z) :
    Moves P t R W M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h _ live
  obtain ⟨u,b,hb⟩ := k.receive ha N
  exact ⟨u,a.pureEnd b,hb⟩

theorem Moves.append (h : Moves P t R W M N v y) (k : Moves P t S U M N y z)
    (sub : ∀ l, S l → R l) (free : ∀ l, W l → ¬S l) :
    Moves P t R (fun l => W l ∨ U l) M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h _ live
  obtain ⟨u,b,hb⟩ := k _ ha
  exact ⟨u,a.follow b sub free,hb⟩

theorem Moves.chain (h : Moves P t R W M N v y) (k : Moves P t R U M N y z)
    (free : ∀ l, W l → ¬R l) :
    Moves P t R (fun l => W l ∨ U l) M N v z :=
  h.append k (fun _ => id) free

theorem Moves.read (h : Moves P t R W M N v z) (sub : ∀ l, R l → S l) :
    Moves P t S W M N v z := by
  intro s live
  obtain ⟨a,r,h⟩ := h _ live
  exact ⟨a,r.read sub,h⟩

theorem Moves.cast (h : Moves P t R W M N v z) (eq : ∀ l, W l ↔ U l) :
    Moves P t R U M N v z := (funext fun l => propext (eq l)) ▸ h

end PtxSym.Block.Scalar
