import PE.ExpLUT.WordAxis

/-! # Changes of layout at the start and end of a tier -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordLayout
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open WordAxis (Start Stop upper lower position position_run)
open FlatPack (mu moves)
open Sweep.Router (moves_append)

def changes :=
  ["mid","period","block"] ++ WordMirror.changes ++ WordWire.changes

structure Marked (s : Bank D) (g : Shape) : Prop where
  unit : s "U" 0 = 1
  val : s "spread" 0 = ↑g.e

theorem Marked.next (m : Marked s g) (f : Preserves s t changes) : Marked t g :=
  ⟨by rw [f _ (by decide),m.unit],by rw [f _ (by decide),m.val]⟩

theorem reflect_run (l : Start) (u : Stop) (h : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hd : g.e+3 ≤ R) (m : Marked s g)
    (hl : 0 < lower g l) (hu : lower g l ≤ upper R g u)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (reflect l u) s t ∧ Preserves s t changes ∧ Marked t g ∧
      Has (t "X") 0 (2^R) (moves R (GapRotate.mirror (lower g l) (upper R g u)) x) := by
  obtain ⟨a,ra,fa,lo,hi⟩ := position_run (κ := κ) l u h m.unit m.val hd
  obtain ⟨t,rt,ft,out⟩ := WordMirror.runs (κ := κ) h alloc
    (by rw [fa _ (by decide),m.unit]) lo hi hl hu (by cases u <;> simp [upper,hd])
    (x := x) (by rw [fa _ (by decide)]; exact hx)
  have f : Preserves s t changes := (fa.chain ft).more (by simp [changes]; grind)
  exact ⟨t,.cons ra (.cons rt .nil),f,m.next f,out⟩

theorem wire_run (l : Start) (op : WordWire.Action) (h : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hd : g.e+3 ≤ R) (m : Marked s g)
    (hl : lower g l < R) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (wire l op) s t ∧ Preserves s t changes ∧ Marked t g ∧
      Has (t "X") 0 (2^R) (WordWire.effect R (lower g l) x op) := by
  obtain ⟨a,ra,fa,lo,_⟩ := position_run (κ := κ) l .endGrid h m.unit m.val hd
  obtain ⟨t,rt,ft,out⟩ := WordWire.runs (κ := κ) op h alloc
    (by rw [fa _ (by decide),m.unit]) lo hl
    (x := x) (by rw [fa _ (by decide)]; exact hx)
  have f : Preserves s t changes := (fa.chain ft).more (by simp [changes]; grind)
  exact ⟨t,.cons ra (.cons rt .nil),f,m.next f,out⟩

theorem front_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hg : 3 ≤ g.e) (hd : g.e+3 ≤ R) (ms : Marked s g) (xs : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e front s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (GapRotate.prepare R g x) := by
  have hm : mu g = g.e - g.e/2 := rfl
  obtain ⟨a,ra,fa,ma,xa⟩ := reflect_run (κ := κ) .exponent .endArena h alloc hd ms
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xs
  obtain ⟨b,rb,fb,mb,xb⟩ := reflect_run (κ := κ) .grid .endArena h alloc hd ma
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xa
  obtain ⟨c,rc,fc,mc,xc⟩ := reflect_run (κ := κ) .low .endGrid h alloc hd mb
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xb
  obtain ⟨d,rd,fd,md,xd⟩ := wire_run (κ := κ) .low (.pad false) h alloc hd mc
    (by simp only [lower]; omega) xc
  obtain ⟨u,ru,fu,mu,xu⟩ := wire_run (κ := κ) .flag (.pad false) h alloc hd md
    (by simp only [lower]; omega) xd
  obtain ⟨t,rt,ft,_,xt⟩ := wire_run (κ := κ) .pitch (.pad false) h alloc hd mu
    (by simp only [lower]; omega) xu
  refine ⟨t,(.cons ra (.cons rb (.cons rc (.cons rd (.cons ru (.cons rt .nil)))))),
    (((((fa.again fb).again fc).again fd).again fu).again ft),?_⟩
  rw [GapRotate.prepare,GapRotate.toButterfly,GapRotate.shift,moves_append,moves_append]
  exact xt

theorem inject_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hg : 3 ≤ g.e) (hd : g.e+3 ≤ R) (ms : Marked s g) (xs : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e inject s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (Timeline.beginData R true g x) := by
  have hm : mu g = g.e - g.e/2 := rfl
  obtain ⟨a,ra,fa,ma,xa⟩ := reflect_run (κ := κ) .flag .endArena h alloc hd ms
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xs
  obtain ⟨b,rb,fb,mb,xb⟩ := reflect_run (κ := κ) .next .endArena h alloc hd ma
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xa
  obtain ⟨c,rc,fc,mc,xc⟩ := wire_run (κ := κ) .pitch (.gate .route) h alloc hd mb
    (by simp only [lower]; omega) xb
  obtain ⟨d,rd,fd,md,xd⟩ := wire_run (κ := κ) .flag (.pad false) h alloc hd mc
    (by simp only [lower]; omega) xc
  obtain ⟨u,ru,fu,mu,xu⟩ := wire_run (κ := κ) .pitch (.pad true) h alloc hd md
    (by simp only [lower]; omega) xd
  obtain ⟨t,rt,ft,_,xt⟩ := reflect_run (κ := κ) .pitch .endGrid h alloc hd mu
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xu
  refine ⟨t,(.cons ra (.cons rb (.cons rc (.cons rd (.cons ru (.cons rt .nil)))))),
    (((((fa.again fb).again fc).again fd).again fu).again ft),?_⟩
  rw [Timeline.beginData,ite_eq_left (by rfl),GapRotate.inject,GapRotate.toOdd,GapRotate.shift,
    moves_append,moves_append,(WordAxis.equalities g).2,(WordAxis.equalities g).1]
  exact xt

theorem shrink_run (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hg : 3 ≤ g.e) (hd : g.e+3 ≤ R) (ms : Marked s g) (xs : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e shrink s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (GapRotate.compress R g x) := by
  have hm : mu g = g.e - g.e/2 := rfl
  obtain ⟨a,ra,fa,ma,xa⟩ := wire_run (κ := κ) .flag (.gate .minus) h alloc hd ms
    (by simp only [lower]; omega) xs
  obtain ⟨b,rb,fb,mb,xb⟩ := wire_run (κ := κ) .pitch (.gate .route) h alloc hd ma
    (by simp only [lower]; omega) xa
  obtain ⟨c,rc,fc,mc,xc⟩ := reflect_run (κ := κ) .next .endArena h alloc hd mb
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xb
  obtain ⟨d,rd,fd,_,xd⟩ := reflect_run (κ := κ) .flag .endArena h alloc hd mc
    (by simp only [lower]; omega) (by simp only [lower,upper]; omega) xc
  refine ⟨d,(.cons ra (.cons rb (.cons rc (.cons rd .nil)))),
    (((fa.again fb).again fc).again fd),?_⟩
  rw [GapRotate.compress,GapRotate.fromOdd,GapRotate.unshift,moves_append,moves_append]
  exact xd

theorem begin_run (inv : Bool) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hg : 3 ≤ g.e) (hd : g.e+3 ≤ R) (ms : Marked s g) (xs : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (beginNode inv) s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (Timeline.beginData R inv g x) := by
  cases inv
  · exact front_run h alloc hg hd ms xs
  · exact inject_run h alloc hg hd ms xs

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordLayout
