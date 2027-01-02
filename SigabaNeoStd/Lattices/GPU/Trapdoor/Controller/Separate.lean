import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Fourier

/-! # Separation of all ordinary and tiled transform jobs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Fourier

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {q : Fourier} {u : Buffers} {i r : ℕ} {B : Bank} {l : Loc}

namespace Part

theorem index (c k : (q.plan u i r).Index)
    (e : c.val/r = k.val/r) (n : c.val%r+i = k.val%r+i) : c = k := by
  apply Fin.ext
  exact (Nat.div_add_mod c.val r).symm.trans <|
    (congrArg₂ (· + ·) (congrArg (r * ·) e) (Nat.add_right_cancel n)).trans
      (Nat.div_add_mod k.val r)

theorem destination (h : q.Part u i r) (c : (q.plan u i r).Index)
    (x : (q.job i r B c).dest (q.plan u i r) l) :
    inside (q.dst (c.val/r)) q.len l :=
  (inside.ofRegion (a:=q.target (c.val/r) (c.val%r+i)) (w:=q.w) (n:=q.n) x).offset
    (within_extent (h.valid.number_lt c) ..)

theorem original (h : q.Part u i r) (c : (q.plan u i r).Index)
    (x : (q.job i r B c).source (q.plan u i r) l) :
    inside (q.src (c.val/r)) q.len l :=
  (inside.ofRegion (a:=q.source (c.val/r) (c.val%r+i)) (w:=q.w) (n:=q.n) x).offset
    (within_extent (h.valid.number_lt c) ..)

theorem separate (h : q.Part u i r) : Ntt.Separate (q.plan u i r) (q.job i r B) := by
  constructor
  · intro c k l w x
    have b := table_end (h.tag _ (h.zlt k)) q.inv
    have free : apart (q.dst (c.val/r)) q.len (q.table (k.val/r)) (8*(2*q.n+2)) := by
      rcases h.key _ (h.zlt c) with a|a
      · exact .inl a
      · exact .inr (.inr (b.trans a))
    exact free.exclude (h.destination c w) (inside.ofRegion x)
  · intro c k l w x
    have z : c.val/r = k.val/r := by
      by_contra ne
      exact (h.different _ (h.zlt c) _ (h.zlt k) ne).exclude
        (h.destination c w) (h.destination k x)
    apply index c k z
    have a : inside (q.target (c.val/r) (c.val%r+i)) (q.w*q.n) l := inside.ofRegion w
    rw [z] at a
    exact extent_distinct h.step a (inside.ofRegion x)
  · intro c k x hx y hy l w a
    rcases h.aliasing _ (h.zlt c) _ (h.zlt k) with ⟨e,z⟩|miss
    · have w' : (q.target (c.val/r) (c.val%r+i)).cell q.w x l := w
      have a' : (q.source (k.val/r) (k.val%r+i)).cell q.w y l := a
      unfold target at w'
      unfold source at a'
      rw [z] at w'
      have n := extent_distinct (w:=q.w) (n:=q.n) (i:=c.val%r+i) (j:=k.val%r+i)
        (a:=q.src (k.val/r)) (l:=l) h.step (inside.ofRegion ⟨x,hx,w'⟩)
          (inside.ofRegion ⟨y,hy,a'⟩)
      rw [n] at w'
      exact ⟨index c k e n,Span.unique w' a'⟩
    · exact (miss.exclude (h.destination (B:=B) c ⟨x,hx,w⟩)
        (h.original (B:=B) k ⟨y,hy,a⟩)).elim

end Part

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Fourier
