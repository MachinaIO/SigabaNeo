import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Uniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.PublicBound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Subtract

/-! # The interleaved public row of one key tower -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {s : Shape} {u : Buffers} {t : Modulus} {i j : ℕ} {B : Bank} {τ : WordTape}

def rowNTT (s : Shape) (t : Modulus) (i : ℕ) :=
  publicTransform s .key true i t (row s .key i) s.m s.count

def tempNTT (s : Shape) (t : Modulus) (i : ℕ) :=
  publicTransform s .key true i t temp (s.width*s.m) 1

def product (s : Shape) (t : Modulus) (i : ℕ) :=
  publicProduct s i t (row s .key i) temp (tail s i) s.width s.m s.count

def value (s : Shape) (i : ℕ) (B : Bank) (j : ℕ) :=
  Bank.word B 6 ((tail s i).start+8*Subtract.slot s j) 8

def subtract (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) (B : Bank) :=
  u.save (Word.scatter (Bank.memory B) s.cells
    (Subtract.edits s t i (tail s i).start (value s i B)))

theorem rowPtr (s : Shape) (u : Buffers) (m : Role) (i : ℕ) :
    ptr u (row s m i) = Launch.publicRow s (u.addresses m) i := (Nat.add_assoc ..).symm

theorem tailPtr (s : Shape) (u : Buffers) (i : ℕ) :
    ptr u (tail s i) = Launch.publicRow s (u.addresses .key) i+8*s.m*s.count*s.n := by
  rw [← rowPtr]
  exact (Nat.add_assoc ..).symm

theorem tempPtr (u : Buffers) : ptr u temp = (u.addresses .key).temp := Nat.add_zero _

theorem row_valid (h : Setup s .key u) (g : Tower s t i) : (rowNTT s t i).Valid u :=
  public_valid h g (h.rowWindow g.index h.shape.m_range.1 (Nat.le_add_right ..))
    h.shape.towers (.inr (Nat.le_add_right ..)) rfl

theorem temp_valid (h : Setup s .key u) (g : Tower s t i) : (tempNTT s t i).Valid u := by
  refine public_valid h g ?_ (by decide) (.inl (by decide)) rfl
  rw [extent_dense _ _ _ (Nat.mul_pos h.shape.width_pos h.shape.m_range.1)]
  exact h.tempWindow

theorem product_valid (h : Setup s .key u) (g : Tower s t i) :
    (product s t i).Part u 0 s.width := by
  have hm := h.shape.m_range
  have hw := h.shape.width_le
  refine public_part h g ⟨h.shape.width_pos,by omega⟩ hm h.shape.towers
    (h.rowWindow g.index hm.1 (Nat.le_add_right ..)) h.tempWindow
    (h.tailWindow g.index) rfl (.inr (.inr ?_)) (.inl (show 6 ≠ 3 by decide))
  exact Nat.add_le_add_left ((Nat.le_add_left _ _).trans (pub_bound s g.index hm.1)) _

theorem subtract_width (s : Shape) : 8*Subtract.span s = extent 8 s.n s.count s.width := by
  unfold Subtract.span extent; ring

theorem subtract_run (h : Setup s .key u) (g : Tower s t i)
    (fit : (Subtract.descriptor s (ptr u (tail s i)) i t).Fits KeyOp.sizes) (B : Bank) :
    let C := (product s t i).execute u 0 s.width B
    Step u KeyOp.artifact (Subtract.descriptor s (ptr u (tail s i)) i t)
      C (subtract s u t i C) := by
  let C := (product s t i).execute u 0 s.width B
  let p := ptr u (tail s i)
  let P := Subtract.prog s p i t (u.heap C)
  have ready := KeyOp.ready fit (h.valid.placed C)
  have start : u.Initial C P.init := Buffers.initial (ℓ:=Subtract.call s p i t (u.heap C)) rfl _
  have run := Subtract.run h.shape (g.valid h.shape) (h.shape.valid t g.member).2 g.index
    (h.valid.placed C) ready.admitted
    ((h.tailWindow g.index).region h.valid (by decide) (subtract_width s).le)
    (value s i C) (fun _ _ => start.word (k:=6) (by decide) _ _)
    (fun _ hj => public_result (product_valid h g) B hj)
  exact Step.of_total ready run (start.copies.scatter (n:=s.cells)
    (g:=Subtract.edits s t i (tail s i).start (value s i C)))

theorem Prior.row (p : Prior s τ j B) (h : Setup s .key u) (g : Tower s t i) :
    Prior s τ j ((rowNTT s t i).apply u B) :=
  p.keep ((row_valid h g).keeps B h.keyTape (fun _ _ => .inl (show 6 ≠ 4 by decide)))
    ((row_valid h g).keeps B (h.secretWindow (by decide))
      (fun _ _ => .inr (.inl (row_end (m:=.key) s g.index h.shape.m_range.1
        (Nat.le_add_right ..)))))

theorem Prior.temp (p : Prior s τ j B) (h : Setup s .key u) (g : Tower s t i) :
    Prior s τ j ((tempNTT s t i).apply u B) :=
  p.keep ((temp_valid h g).keeps B h.keyTape (fun _ _ => .inl (show 3 ≠ 4 by decide)))
    ((temp_valid h g).keeps B (h.secretWindow (by decide))
      (fun _ _ => .inl (show 3 ≠ 6 by decide)))

theorem Prior.dot (p : Prior s τ j B) (h : Setup s .key u) (g : Tower s t i) :
    Prior s τ j ((product s t i).execute u 0 s.width B) := by
  refine p.keep ((product_valid h g).keeps B h.keyTape (fun _ _ => .inl (show 6 ≠ 4 by decide)))
    ((product_valid h g).keeps B (h.secretWindow (by decide)) ?_)
  intro z _
  have e : (product s t i).outLen = extent 8 s.n s.count s.width := by
    simp only [product,publicProduct,Multiply.outLen,Nat.mul_one]
  rw [e]
  exact .inr (.inl (tail_end h.shape g.index))

theorem subtract_keeps {a : Span} {w n : ℕ} (h : Setup s .key u)
    (win : Window u a w n) (t : Modulus) (B : Bank)
    (free : apart (tail s i) (extent 8 s.n s.count s.width) a n) :
    Keeps a n B (subtract s u t i B) := by
  refine Keeps.scatter win ?_
  rintro j hj l x ⟨e,he,hc⟩
  obtain rfl := List.mem_singleton.mp he
  apply free.exclude _ x
  rw [← subtract_width]
  exact inside.ofRegion (a:=tail s i) (w:=8) (n:=Subtract.span s)
    ⟨Subtract.slot s j,Subtract.slot_lt h.shape hj,hc⟩

theorem Prior.sub (p : Prior s τ j B) (h : Setup s .key u) (g : Tower s t i) :
    Prior s τ j (subtract s u t i B) :=
  p.keep (subtract_keeps h h.keyTape t B (.inl (show 6 ≠ 4 by decide)))
    (subtract_keeps h (h.secretWindow (by decide)) t B (.inr (.inl (tail_end h.shape g.index))))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key
