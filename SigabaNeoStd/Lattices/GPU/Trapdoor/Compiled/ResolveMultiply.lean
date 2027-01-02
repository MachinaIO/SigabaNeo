import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveProducts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveScale

/-! # The distance square and factored denominator in the two samplers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


variable {v w b f : ℕ}

def args (a : Site) (x v w k b f : ℕ) := point (a.pc 333)
  [(a.r 347,a.frame.base),(a.r 348,b),(a.r 349,f),(a.r 350,Mac.chunk x 0),
    (a.r 351,Mac.chunk x 1),(a.r 352,Mac.chunk v 0),(a.r 353,Mac.chunk v 1),
    (a.r 354,Mac.chunk w 0),(a.r 355,Mac.chunk w 1),(a.r 356,2^k),(a.r 357,Mac.chunk x 2),
    (a.r 358,atWord a 12)]

def factors (a : Site) (v w k : ℕ) : Bindings :=
  [(a.r 352,Mac.chunk v 0),(a.r 353,Mac.chunk v 1),(a.r 354,Mac.chunk w 0),
    (a.r 355,Mac.chunk w 1),(a.r 356,2^k)]

def squared (a : Site) (x v w k b f : ℕ) := point (a.pc 493)
  ((a.r 347,a.frame.base)::(a.r 348,b)::(a.r 349,f)::factors a v w k ++
    [(a.r 358,atWord a 12)] ++ numerator a x)

def addressed (a : Site) (x v w k b f : ℕ) := point (a.pc 497)
  ((a.r 348,b)::(a.r 349,f)::factors a v w k ++ numerator a x ++ destinations a)

private theorem preserved {j : ℕ} (h : ∀ r, above a j r = false → z.regs r = s.regs r) :
    Kept (a.r j) s z := by
  intro r hr i hi
  rw [h r (decide_eq_false (Nat.not_le_of_gt hr))]
  exact hi

theorem square (u : Ready a P t) (hx : x < 2^192) :
    Preserves P t (a.r 359) blank blank M N
      (args a x v w k b f) (squared a (x*x) v w k b f) := by
  intro s h
  let d : Mac.Data ⟨6,none⟩ := ⟨x,hx,Fixed.word x,fun _ _ => Nat.mod_mod ..⟩
  have file : Mac.Reads d s (sqSources a) := by
    intro r v e
    simp only [sqSources,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e <;> cases e <;> exact h.reg _ _ (by cases a <;> rfl)
  obtain ⟨z,go,ok,pc,out,rest⟩ :=
    Mac.verified (R:=blank) (M:=M) (N:=N) file.tracks h.safe h.pc u.code (squareCode a)
  have save := preserved rest
  have words := out.output hx
  refine ⟨z,go,(Live.refl ok).cut (pc.trans (by cases a <;> rfl)) ?_,save⟩
  exact ⟨save (a.r 347) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 348) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 349) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 352) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 353) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 354) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 355) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 356) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 358) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    words 0 (by decide),words 1 (by decide),words 2 (by decide),
    words 3 (by decide),words 4 (by decide),words 5 (by decide),
    words 6 (by decide),words 7 (by decide),words 8 (by decide),
    words 9 (by decide),words 10 (by decide),words 11 (by decide),True.intro⟩

theorem address (u : Ready a P t) :
    Preserves P t (a.r 347) blank blank M N
      (squared a x v w k b f) (addressed a x v w k b f) := by
  refine preserves (path:=.read (.block 4 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,4,rfl,rfl,kept% 24]

theorem multiply (u : Ready a P t) (hv : v < 2^128) (hw : w < 2^128) :
    Preserves P t (a.r 523) blank blank M N
      (addressed a x v w k b f) (products a x (v*w) k) := by
  intro s h
  let d : Mac.Data ⟨4,some v⟩ := ⟨w,hw,Fixed.word w,fun _ _ => Nat.mod_mod ..⟩
  have file : Mac.Reads d s (mulSources a) := by
    intro r val e
    simp only [mulSources,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e|e <;> cases e <;> exact h.reg _ _ (by cases a <;> rfl)
  obtain ⟨z,go,ok,pc,out,rest⟩ :=
    Mac.verified (R:=blank) (M:=M) (N:=N) file.tracks h.safe h.pc u.code (productCode a v)
  have save := preserved rest
  have words : ∀ i < 8, z.regs (mulReg a i) = some (Fixed.word (v*w) i) := out.output hv
  refine ⟨z,go,(Live.refl ok).cut (pc.trans (by cases a <;> rfl)) ?_,save⟩
  exact ⟨save (a.r 356) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 363) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 385) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 413) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 440) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 466) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 491) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 496) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 501) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 506) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 511) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 516) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 518) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    words 0 (by decide),words 1 (by decide),words 2 (by decide),
    words 3 (by decide),words 4 (by decide),words 5 (by decide),
    words 6 (by decide),words 7 (by decide),
    save (a.r 519) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 520) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 521) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 522) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),
    save (a.r 358) (by cases a <;> decide) _ (h.reg _ _ (by cases a <;> rfl)),True.intro⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
