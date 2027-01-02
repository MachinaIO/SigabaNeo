import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Root
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Public
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Uniform

/-! # The first public tower chooses one shared secret -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {s : Shape} {t : Modulus} {u : Buffers} {i n k b w : ℕ}
  {τ : WordTape} {B : Bank} {M N : Mem}

def args (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) : Compiled.Uniform.Args :=
  ⟨s,t,i,u.base 6,u.base 4,u.base 3⟩

def uniformImage (s : Shape) (u : Buffers) (τ : WordTape) (t : Modulus) (i : ℕ) (B : Bank) :=
  let q := args s u t i
  Word.reported (Bank.memory B) q.count (q.edits τ) 6 s.keyStatus
    (Bank.word B 6 s.keyStatus 4) (q.report τ)

def uniform (s : Shape) (u : Buffers) (τ : WordTape) (t : Modulus) (i : ℕ) (B : Bank) :=
  u.save (uniformImage s u τ t i B)

theorem args_valid (h : Setup s .key u) (g : Tower s t i) :
    (args s u t i).Valid :=
  ⟨h.shape,g.valid h.shape,(h.shape.valid t g.member).2,g.index⟩

theorem regions (h : Setup s .key u) (t : Modulus) (i : ℕ) (B : Bank) :
    (args s u t i).Regions (u.heap B) := by
  let q := args s u t i
  have below : s.secret 0 ≤ s.keyBytes := by
    unfold Shape.secret Shape.keyBytes Shape.bound; rw [Nat.mul_assoc 8]; omega
  have rowSize : s.row+8*q.publicSize ≤ s.keyBytes := q.public_end.trans below
  refine ⟨h.region (show 4 < 9 by decide) (Nat.add_zero _).symm rfl (by decide) ?_,
    h.keyRegion ?_ (by decide) rowSize,?_,?_,?_,?_⟩
  · change 0+8*s.keyWords ≤ 8*s.keyWords; omega
  · rw [row_eq]; omega
  · exact (h.secretWindow (z:=0) (by decide)).region h.valid (by decide) (low_size s).le
  · exact (h.secretWindow (z:=1) (by decide)).region h.valid (by decide) (low_size s).le
  · exact h.region (show 3 < 9 by decide) (Nat.add_zero _).symm rfl (by decide)
      (Nat.zero_add _).le
  · exact h.keyFlagWindow.region h.valid (by decide) (Nat.mul_one _).le

theorem prior_kept (h : Setup s .key u) (g : Tower s t i)
    {a : Span} {w n : ℕ} (win : Window u a w n)
    (extra : ∀ l, inside a n l → (args s u t i).extra l) (B : Bank) (τ : WordTape) :
    Keeps a n B (uniform s u τ t i B) := by
  let q := args s u t i
  have v := args_valid h g
  refine Keeps.save win ?_
  intro l hl
  have read := extra l hl
  exact (Word.frame l (fun hit => q.status_free l hit read)).symm.trans
    (Word.scatter_miss (fun _ hi write => (v.disjoint hi l write).1 read))

theorem first (h : Setup s .key u) (g : Tower s t i)
    (B : Bank) (τ : WordTape) (zero : i = 0) : low s τ (uniform s u τ t i B) := by
  let q := args s u t i
  let P := q.prog (u.heap B)
  have start : u.Initial B P.init := Buffers.initial (ℓ:=q.call (u.heap B)) rfl _
  let seed := Bank.word B 6 s.keyStatus 4
  have same : Copies (q.result (u.heap B) τ seed) (uniformImage s u τ t i B) :=
    start.copies.reported
  refine (h.secretWindow (z:=0) (by decide)).array (low_size s).le ?_
  have after := Compiled.Uniform.Args.after_secret (heap:=u.heap B) (tape:=τ) (seed:=seed)
    (args_valid h g) zero (j:=0) (by decide)
  intro j hj
  refine ⟨(after j hj).1, fun v hv => ?_⟩
  obtain ⟨_,a,b⟩ := same 6 (by decide) (s.secret 0+4*j+v)
  exact (b.trans a.symm).trans ((after j hj).2 _ hv)

theorem next (h : Setup s .key u) (g : Tower s t i) (p : Prior s τ i B) :
    Prior s τ (i+1) (uniform s u τ t i B) := by
  have keep := prior_kept h g h.keyTape (fun _ x => .inr (.inl x)) B τ
  refine ⟨keep.array p.tape rfl le_rfl le_rfl,fun _ => ?_⟩
  by_cases z : i = 0
  · exact first h g B τ z
  have w : Window u (Area.secret s .key 0) 4 (4*(s.m*s.cells)) := by
    rw [low_size]; exact h.secretWindow (by decide)
  have eq := prior_kept h g w (fun _ x => .inr (.inr ⟨z,x⟩)) B τ
  exact eq.array (p.secret z) rfl le_rfl le_rfl

theorem uniform_run (h : Setup s .key u) (g : Tower s t i) (p : Prior s τ i B)
    (fit : (args s u t i).descriptor.Fits KeyOp.sizes) :
    Step u KeyOp.artifact (args s u t i).descriptor B (uniform s u τ t i B) := by
  let q := args s u t i
  let P := q.prog (u.heap B)
  have a : u.Initial B P.init := Buffers.initial (ℓ:=q.call (u.heap B)) rfl _
  have ready := KeyOp.ready fit (h.valid.placed B)
  have prior : q.Prior P.init τ := fun ne j hj =>
    a.atWord (k:=6) (by decide) (p.secret ne j hj)
  have run := Compiled.Uniform.Args.run (tape:=τ) (args_valid h g) (h.valid.placed B)
    (regions h t i B) ready.admitted (fun j hj => a.atWord (k:=4) (by decide) (p.tape j hj))
    prior (a.word (k:=6) (by decide) s.keyStatus 4)
  exact Step.of_total ready run (show Copies _ (uniformImage s u τ t i B) from a.copies.reported)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key
