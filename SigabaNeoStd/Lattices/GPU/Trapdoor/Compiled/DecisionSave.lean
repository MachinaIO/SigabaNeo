import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInterval

/-! # Memory image of a completed or suspended decision -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 40960
set_option maxHeartbeats 5600000


deriving instance DecidableEq for Mode

namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y n w a : ℕ}

def verdict : Option Bool → ℕ
  | some true => 0
  | some false => 4
  | none => 5

def baseCoin (p : Plan) := p.s.drawBytes+p.s.comparison
def baseSum (p : Plan) := p.s.drawBytes+p.s.sum
def baseTail (p : Plan) := p.s.drawBytes+p.s.tailBound

def remember (p : Plan) (d : Data) (M : Mem) :=
  if p.mode = .first then Word.paint M 3 p.baseCoin 8 (fun i => decide (i < 3)) d.comparison
  else M

def save (p : Plan) (d : Data) (x y : ℕ) (M : Mem) :=
  p.flag (Word.paint (Word.paint (p.remember d M) 3 p.baseSum 4
    (fun i => decide (i < 11)) (Fixed.word x)) 3 p.baseTail 4
    (fun i => decide (i < 8)) (Fixed.word y)) 5

def endImage (p : Plan) (d : Data) (x y : ℕ) (M : Mem) (o : Option Bool) :=
  match o with
  | none => p.save d x y M
  | some b => p.flag M (verdict (some b))

def chain (a w : ℕ) (rest : WriteSet) (i : ℕ) : ℕ → WriteSet
  | 0 => rest
  | n+1 => fun l => bytes 3 (a+w*i) w l ∨ chain a w rest (i+1) n l

def suspended (p : Plan) : WriteSet :=
  let common := chain p.baseSum 4 (chain p.baseTail 4 blank 0 8) 0 11
  fun l => p.status l ∨ p.mode.atSite (chain p.baseCoin 8 common 0 3) common l

def laterReads (p : Plan) (l : Loc) :=
  (Word.Param l ∨ ∃ i, l = .heap 4 i) ∨ Depot.region p.mode.frameSpace lead 16 11 l

theorem readLater (p : Plan) (l : Loc) (h : p.laterReads l) : p.readSet l := by
  rcases h with (h|⟨i,rfl⟩)|h
  · exact p.param _ h
  · exact .inl (.inr ⟨_,_,rfl⟩)
  · exact .inr (h.whole (by have := p.room;omega))

theorem distinctRead (p : Plan) (a w l) (h : bytes 3 a w l) : ¬p.laterReads l := by
  obtain ⟨_,_,rfl⟩ := h
  rintro ((⟨_,_,e⟩|⟨_,e⟩)|g)
  · cases e
  · cases e
  · exact g.private.alloc _ _ rfl

theorem chain_iff :
    chain a w W i n l ↔ (∃ j < n, bytes 3 (a+w*(i+j)) w l) ∨ W l := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    simp only [chain,ih]
    constructor
    · rintro (h|⟨j,hj,h⟩|h)
      · exact .inl ⟨0,by omega,h⟩
      · exact .inl ⟨j+1,by omega,by rwa [show i+(j+1) = i+1+j by omega]⟩
      · exact .inr h
    · rintro (⟨_|j,hj,h⟩|h)
      · exact .inl h
      · exact .inr (.inl ⟨j,by omega,by rwa [show i+1+j = i+(j+1) by omega]⟩)
      · exact .inr (.inr h)

theorem suspended_iff :
    p.suspended l ↔ p.status l ∨
    (p.mode = .first ∧ ∃ i < 3, bytes 3 (p.baseCoin+8*i) 8 l) ∨
    (∃ i < 11, bytes 3 (p.baseSum+4*i) 4 l) ∨
    (∃ i < 8, bytes 3 (p.baseTail+4*i) 4 l) := by
  unfold suspended
  cases p.mode <;> simp [Mode.atSite,chain_iff,blank]

theorem suspended_own (l : Loc) (h : p.suspended l) : p.own l := by
  rcases suspended_iff.mp h with h|⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact status_own l h
  all_goals exact .inl ⟨_,rfl⟩

theorem save_out (p : Plan) (d : Data) (x y : ℕ) (M : Mem) (l : Loc)
    (h : ¬p.suspended l) : p.save d x y M l = M l := by
  rw [suspended_iff,not_or,not_or,not_or] at h
  rw [save,flag,← Word.frame l h.1]
  rw [Word.paint_miss l (fun i hi a => h.2.2.2 ⟨i,of_decide_eq_true hi,a⟩) (by decide)]
  rw [Word.paint_miss l (fun i hi a => h.2.2.1 ⟨i,of_decide_eq_true hi,a⟩) (by decide)]
  unfold remember
  split
  · rename_i e
    exact Word.paint_miss l (fun i hi a => h.2.1 ⟨e,i,of_decide_eq_true hi,a⟩) (by decide)
  · rfl

theorem put_same (a w z : ℕ) (e : M l = N l) :
    Word.put M 3 a w z l = Word.put N 3 a w z l :=
  Word.patch_congr (es:=[⟨3,a,w,z⟩]) e

theorem paint_same {f : ℕ → ℕ} {s : ℕ → Bool} (e : M l = N l) :
    Word.paint M 3 a w s f l = Word.paint N 3 a w s f l := by
  cases l <;> try exact e
  simp only [Word.paint,e]

theorem save_same (p : Plan) (d : Data) (x y : ℕ) (e : M l = N l) :
    p.save d x y M l = p.save d x y N l := by
  exact put_same _ _ _ (paint_same (paint_same (show p.remember d M l = p.remember d N l by
    unfold remember;split;exact paint_same e;exact e)))

theorem save_flag (p : Plan) (d : Data) (x y : ℕ) (M : Mem) :
    Word.At (p.save d x y M) 3 p.s.drawStatus 4 5 :=
  p.atFlag _ (by decide)

theorem beforeStatus (p : Plan) (i : ℕ) : p.s.drawStatus+4 ≤ p.s.drawBytes+i := by
  unfold Shape.drawBytes
  omega

theorem save_tail (p : Plan) (d : Data) (x y : ℕ) (M : Mem) :
    ArrayAt (p.save d x y M) 3 p.baseTail 4 8 (Fixed.word y) := by
  intro i hi
  have a := p.beforeStatus p.s.tailBound
  change p.s.drawStatus+4 ≤ p.baseTail at a
  refine ⟨Fixed.word_lt _ _,fun j hj => ?_⟩
  unfold save flag
  rw [← Word.frame _ (by rintro ⟨k,hk,e⟩; have := (Loc.heap.inj e).2;omega)]
  exact (Word.atPaint (f:=Fixed.word y) (i:=i) (select:=fun i => decide (i < 8))
    (decide_eq_true hi) (Fixed.word_lt _ _)).2 j hj

theorem save_sum (p : Plan) (d : Data) (x y : ℕ) (M : Mem) :
    ArrayAt (p.save d x y M) 3 p.baseSum 4 11 (Fixed.word x) := by
  intro i hi
  have a := p.beforeStatus p.s.sum
  change p.s.drawStatus+4 ≤ p.baseSum at a
  have b : p.baseTail = p.baseSum+44 := by unfold baseTail baseSum Shape.tailBound Shape.sum;omega
  refine ⟨Fixed.word_lt _ _,fun j hj => ?_⟩
  unfold save flag
  rw [← Word.frame _ (by rintro ⟨k,hk,e⟩; have := (Loc.heap.inj e).2;omega)]
  rw [Word.paint_miss _ (by
    intro k _
    rintro ⟨r,hr,e⟩
    have := (Loc.heap.inj e).2;omega) (by decide)]
  exact (Word.atPaint (f:=Fixed.word x) (i:=i) (select:=fun i => decide (i < 11))
    (decide_eq_true hi) (Fixed.word_lt _ _)).2 j hj

theorem Link.save_coin (b : p.Link heap d) (x y : ℕ) (h : p.Same heap M) :
    ArrayAt (p.save d x y M) 3 p.baseCoin 8 3 d.comparison := by
  intro i hi
  have a := p.beforeStatus p.s.comparison
  change p.s.drawStatus+4 ≤ p.baseCoin at a
  have t : p.baseTail = p.baseCoin+68 := by unfold baseTail baseCoin Shape.tailBound;omega
  have s : p.baseSum = p.baseCoin+24 := by unfold baseSum baseCoin Shape.sum;omega
  refine ⟨b.coin_lt i hi,fun j hj => ?_⟩
  unfold save flag
  rw [← Word.frame _ (by rintro ⟨k,hk,e⟩; have := (Loc.heap.inj e).2;omega)]
  rw [Word.paint_miss _ (by
    intro k _
    rintro ⟨r,hr,e⟩
    have := (Loc.heap.inj e).2;omega) (by decide)]
  rw [Word.paint_miss _ (by
    intro k _
    rintro ⟨r,hr,e⟩
    have := (Loc.heap.inj e).2;omega) (by decide)]
  unfold remember
  split
  · exact (Word.atPaint (f:=d.comparison) (i:=i) (select:=fun i => decide (i < 3))
      (decide_eq_true hi) (b.coin_lt i hi)).2 j hj
  · rename_i e
    have r : p.mode = .refill := by cases u : p.mode with
      | first => exact (e u).elim
      | refill => rfl
    have old := b.input.coins i hi
    rw [coinSlot,coinStart,r] at old
    rw [h _ (.inr ⟨_,_,rfl⟩)]
    exact old.2 j hj
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
