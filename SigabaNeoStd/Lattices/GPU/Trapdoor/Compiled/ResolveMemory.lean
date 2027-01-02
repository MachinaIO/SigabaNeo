import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePoints

/-! # Isolation of the three private arrays across long division -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


variable {L : Mem} {v : Thread} {p x' : ℕ}

def image (a : Site) (x y q : ℕ) (M : Mem) :=
  Depot.image a.frame 30 8 (fun _ _ => q)
    (Depot.image a.frame 18 12 (fun _ _ => y) (Depot.image a.frame 0 12 (fun _ _ => x) M))

theorem snapshot (a : Site) (t : Threads n m) (x y q : ℕ) (M : Mem) :
    Registers a t (image a x y q M) x y q :=
  ⟨((Depot.holds _ _ 0 12 (fun _ _ => x) _).far (by decide) _).far (by decide) _,
   (Depot.holds _ _ 18 12 (fun _ _ => y) _).far (by decide) _,
   Depot.holds _ _ 30 8 (fun _ _ => q) _⟩

theorem agrees (h : has a t j k x M) (g : has a t j k x N)
    (l : Loc) (w : writes a t j k l) : M l = N l := by
  obtain ⟨i,hi,r,hr,rfl⟩ := w
  exact (h i hi r hr).trans (g i hi r hr).symm

theorem within (l : Loc) (c : changes a t l) : inputs a t l := c.imp_right Or.inr

theorem unchanged (h : Registers a t M x y q) (g : Registers a t N x' y p)
    (l : Loc) (w : inputs a t l) (miss : ¬ changes a t l) : M l = N l := by
  exact agrees h.divisor g.divisor _ ((w.resolve_left (fun z => miss (.inl z))).resolve_right
    (fun z => miss (.inr z)))

abbrev Update (a : Site) (P : Machine (Threads n m)) (t : Threads n m) (M N : Mem) :=
  Step a P t (inputs a t) (changes a t) M N

theorem successive (h : Registers a t M x y q) (g : Registers a t N x' y p)
    (one : Update a P t M N s v) (two : Update a P t N L v z) :
    Update a P t M L s z := by
  have u := one.seq two (unchanged h g) (fun _ a n => (n a).elim)
  simpa only [or_self] using u

theorem changeNum (h : Registers a t M x y q) (g : Registers a t N x' y q)
    (run : Step a P t blank (num a t) M N s z) : Update a P t M N s z :=
  (run.read (S:=inputs a t) (fun _ z => z.elim)).reframe (fun _ => Or.inl) within
    (fun _ u n => agrees h.bits g.bits _ (u.resolve_left n))

theorem unchangedStep (run : Step a P t (inputs a t) blank M M s z) :
    Update a P t M M s z :=
  run.reframe (fun _ v => v.elim) within (fun _ _ _ => rfl)

theorem changeBit (h : Registers a t M x y q) (g : Registers a t N x y p)
    (hi : i < 8) (same : ∀ j < 8, j ≠ i → Fixed.word p j = Fixed.word q j)
    (run : Step a P t (acc a t) (cell a t (30+i)) M N s z) :
    Update a P t M N s z := by
  refine (run.read (S:=inputs a t) (fun _ u => .inr (.inr u))).reframe
    (fun _ u => .inr ⟨i,hi,u⟩) within ?_
  rintro l (w|⟨j,hj,w⟩) miss
  · exact agrees h.rem g.rem _ w
  · have ne : j ≠ i := by rintro rfl;exact miss w
    obtain ⟨d,hd,rfl⟩ := w
    exact (h.bits j hj d hd).trans (by rw [← same j hj ne]; exact (g.bits j hj d hd).symm)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
