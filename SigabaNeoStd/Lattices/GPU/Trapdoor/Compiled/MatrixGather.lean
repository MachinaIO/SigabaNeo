import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixMeet

/-! # Reassembling four partial sums in the first thread row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def Job.collect (d : Job) (b : Plan) (c : b.Index) (l : Loc) := d.input b c l ∨ area c l
abbrev leader (b : Plan) (t : b.Lanes) := yLane t.2 = 0 ∧ xLane t.2 < b.extent t.1

theorem leave (b : Plan) (t : b.Lanes) :
    taken (either (AluOp.apply (.setp .ne 32 true) [yLane t.2,0])
      (AluOp.apply (.not 1) [on b t])) = decide (¬leader b t) := by
  have h : Cmp.ne.on 32 true (yLane t.2) 0 = decide (yLane t.2 ≠ 0) := by
    rw [← taken_bit (Cmp.ne.on 32 true (yLane t.2) 0)]
    exact nonzero32_eq ((y4 t.2).trans (by decide))
  change taken (either (bit (Cmp.ne.on 32 true (yLane t.2) 0)) _) = _
  rw [h,on]
  unfold leader
  by_cases r : yLane t.2 = 0 <;> by_cases i : xLane t.2 < b.extent t.1 <;>
    simp only [r,i,ne_eq,not_true_eq_false,decide_false,decide_true,not_false_eq_true,
      true_and,false_and] <;> rfl

theorem part_at {a : ℕ} (hi : i < b.extent c) :
    d.part b c (64*a+i) = d.partialSum b i a := by
  have h : i < 64 := hi.trans_le (min_le_left ..)
  simp only [Job.part,localX,localY,Coordinates.low h,Coordinates.high h,ite_eq_left hi]

theorem Setup.partial_lt (u : Setup b d heap c) (hi : i < b.extent c) (hj : j < 4) :
    d.partialSum b i j < 2^64 := by
  have h : i < 64 := hi.trans_le (min_le_left ..)
  rw [← part_at hi]
  exact (slice (t:=(c,⟨64*j+i,by omega⟩)) u).1

theorem gatherAddr (a : Fin 256) (k : ℕ) (hk : k < 4) :
    ofInt 32 ((↑((1024+rowBytes a)%2^32:ℕ):ℤ)+↑(512*k:ℕ)) = 1024+8*(64*k+xLane a) := by
  have := x64 a
  unfold rowBytes
  rw [Nat.shiftLeft_eq]
  rw [← Int.natCast_add,IntOp.asNat]
  omega

theorem readPartial (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) (lead : leader b t)
    (k : ℕ) (hk : k < 4) :
    Load ((b.prog heap).env t) (d.collect b t.1) M (.sp .shared) 8
      (ofInt 32 ((↑((1024+rowBytes t.2)%2^32:ℕ):ℤ)+↑(512*k:ℕ))) (d.partialSum b (xLane t.2) k) := by
  have hi : 64*k+xLane t.2 < 256 := by have := x64 t.2; omega
  rw [gatherAddr t.2 k hk,← part_at lead.2]
  exact a.2.read hi (location t hi) (fun _ x => .inr ⟨_,hi,x⟩)
    (by rw [part_at lead.2]; exact u.partial_lt lead.2 hk)

def Frame.output (b : Plan) (d : Job) (t : b.Lanes) (x : ℕ) : Bindings :=
  (555,x)::Frame.selected b d t

def Frame.product (b : Plan) (d : Job) (t : b.Lanes) :=
  point 733 ((556,bit (!b.acc))::Frame.output b d t (d.product b (xLane t.2)))

def total4 (p : ℕ) (v : ℕ → ℕ) :=
  Ntt.sum64 (v 3) (Ntt.sum64 (v 2) (Ntt.sum64 (v 1) (v 0) p) p) p

theorem gather_eq (u : Setup b d heap t.1) (lead : leader b t) :
    total4 d.p (d.partialSum b (xLane t.2)) = d.product b (xLane t.2) := by
  have h (j : ℕ) (hj : j < 4) := u.partial_lt lead.2 hj
  rw [total4,sumSwap (h _ (by decide : 0 < 4)) (h _ (by decide : 1 < 4)) u.bound,
    sumSwap (Ntt.sum64_lt ..) (h _ (by decide : 2 < 4)) u.bound,
    sumSwap (Ntt.sum64_lt ..) (h _ (by decide : 3 < 4)) u.bound]
  rfl

theorem gather (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) (lead : leader b t) :
    Through (b.prog heap) t (d.collect b t.1) blank M (Frame.barrier b d t 704)
      M (Frame.product b d t) := by
  have p := u.args (t:=t) (fun _ h => a.1 _ (.inl h))
  have g := (leave b t).trans (decide_eq_false (not_not.mpr lead))
  have acc : AluOp.apply (.setp .eq 16 true) [AluOp.apply (.cvt 16 8 true) [b.acc.toNat],0]
      = bit (!b.acc) := by cases b.acc <;> rfl
  have v : d.part b t.1 t.2 = d.partialSum b (xLane t.2) 0 := by
    change (if xLane t.2 < b.extent t.1 then d.partialSum b (xLane t.2) (yLane t.2) else 0) = _
    rw [ite_eq_left lead.2,lead.1]
  have eq : Ntt.sum64 (d.partialSum b (xLane t.2) 3)
      (Ntt.sum64 (d.partialSum b (xLane t.2) 2)
        (Ntt.sum64 (d.partialSum b (xLane t.2) 1) (d.part b t.1 t.2) d.p) d.p) d.p =
      d.product b (xLane t.2) := by rw [v]; exact gather_eq u lead
  let r := d.partialSum b (xLane t.2)
  refine through (C:=raw_matrix_mul_kernel.body)
    (path:=.block 3 [] (.branch false (.block 25
      [.load b.acc.toNat,.load (r 1),.load (r 2),.load (r 3)] .stop))) rfl ?_
  exact path%[3,congrArg some g,Word.load_param p.acc (fun _ h => .inl (.inl h)) [],2,
    readPartial u a lead 1 (by decide),6,readPartial u a lead 2 (by decide),6,
    readPartial u a lead 3 (by decide),7,rfl,rfl,congrArg some acc,congrArg some eq,kept% 9]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
