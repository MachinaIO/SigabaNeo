import SigabaNeoStd.Lattices.GPU.Runtime.GadgetPower

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Gadget} {P : Machine (v.call (.gadget f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.gadget f)).Id} {i k j b x : ℕ}

theorem enabled (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) (on : f.active v i = true) :
    Through P t R W M (f.gate v L i) M (f.loop v L i (digit v i) (f.root v i) 1) := by
  have u := source (d.io t) r
  have args : (v.call (.gadget f)).params = v.s.params (v.args (.gadget f)) := rfl
  have q := u.field args (h.shape.limb i) rfl
  have pair := u.pair args (h.shape.limb i) rfl
  have high := move pair.2 (pairHigh _)
  have root := move (u.scalar args (v.s.has_arg (rootAt h i))) (baseAddress ..)
  have take := congrArg some ((notActive (f.active v i)).trans (show _ = false by simp [on]))
  have e := digit_eq h hi
  have cmp := congrArg (fun z => IntOp.taken (AluOp.apply (.setp .eq 64 true) [z,0])) e
  have test := cmp.trans (zero64 (digit_lt h i))
  rw [loop]
  split
  · rename_i z
    have zero := congrArg some (test.trans (decide_eq_true z))
    refine through (path:=.block 3 [.load (L.outAddrs 0)] (.branch false
      (.block 14 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1)] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[u.output,2,take,5,q,6,pair.1,1,zero,rfl,rfl,kept% 22]
  · rename_i z
    have zero := congrArg some (test.trans (decide_eq_false z))
    refine through (path:=.block 3 [.load (L.outAddrs 0)] (.branch false
      (.block 14 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1)] (.branch false
      (.block 6 [.load ((Wide.mu (v.s.q i)).2),.load (f.root v i)] .stop))))) (d.code t) ?_
    exact path%[u.output,2,take,5,q,6,pair.1,1,zero,high,3,root,1,rfl,rfl,congrArg some e,kept% 26]

theorem compute (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) :
    Through P t R W M (f.gate v L i) M (f.done v L i (f.value v i)) := by
  have u := source (d.io t) r
  cases on : f.active v i
  · have take := congrArg some ((notActive (f.active v i)).trans (show _ = true by simp [on]))
    simp only [value,on,Bool.false_eq_true,ite_false]
    refine through (path:=.block 3 [.load (L.outAddrs 0)] (.branch true .stop)) (d.code t) ?_
    exact path%[u.output,2,take,rfl,rfl,kept% 22]
  · have q := h.shape.q i
    have b : f.root v i < B := Nat.mod_lt _ (by decide)
    have one : 1 < v.s.q i := (h.shape.moduli _ (h.shape.limb i)).1
    refine (enabled h d hi r on).chain ?_
    have run : Through P t R W M (f.loop v L i (digit v i) (f.root v i) 1)
        M (f.done v L i (1*f.root v i^digit v i%v.s.q i)) :=
      Power.run (f.loop v L i) (f.done v L i) q.1 q.2 (fun _ _ => rfl)
        (fun _ _ _ => iteration h d) (digit_lt h i) b one
    rw [one_mul] at run
    rw [value,ite_eq_left on]
    exact run

theorem body (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((f.cycle v L).body i) (Word.put M 6 (v.s.width*i) v.s.width (f.value v i))
      ((f.cycle v L).test (v.call (.gadget f)) (plus i (v.call (.gadget f)).step)) := by
  let after := Word.put M 6 (v.s.width*i) v.s.width (f.value v i)
  refine (load h d hi r).chain ((decideGate h d hi).chain ((compute h d hi r).chain ?_))
  have w := isFour h.shape.width_lt
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 1 [] (.branch true (.block 3 [.store after] (.branch true
      (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[1,take,2,put,rfl,2,rfl,rfl,kept% 21]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 1 [] (.branch false (.branch true (.block 5 [.store after]
      .stop)))) (d.code t) ?_
    exact path%[1,take,rfl,2,put,2,rfl,rfl,kept% 21]

theorem correct (h : Valid v (.gadget f)) (fit : (v.call (.gadget f)).Fits) :
    (v.call (.gadget f)).Correct matrixMulArt (f.value v) :=
  launch v (.gadget f) h fit (f.value v) (f.cycle v) (valid v f)
    (fun d _ _ _ => boot h d) (fun d _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
