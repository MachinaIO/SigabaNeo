import SigabaNeoStd.Lattices.GPU.Runtime.GaussianGeometric

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp

def rejected (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (c : Cursor) (ok : Bool) :=
  point 975 ([(135,ok.toNat),(136,c.left v.words)] ++ tapeRegs v L i c ++ [(133,j)] ++ v.regs L i)

def rawStart (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (k : Draw) :=
  point 322 ([(138,k.value),(135,k.ok.toNat),(136,k.cur.left v.words)] ++
    tapeRegs v L i k.cur ++ outerRegs v L i j)

def rawEnd (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (k r : Draw) :=
  point 365 ([(224,r.value),(226,(k.ok && r.ok).toNat),(225,r.cur.left v.words)] ++
    tapeRegs v L i r.cur ++ [(138,k.value)] ++ outerRegs v L i j)

theorem lengthTest (h : Valid v) (d : Device v.call P L code) (i j : ℕ) (k : Draw) (l : k.value < B) :
    Through P t R W M (lengthEnd v L i j k) M
      (if 2^(63-v.scale) < k.value then rejected v L i j k.cur k.ok else rawStart v L i j k) := by
  have a := h.scale
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show 63-v.scale ≤ 63 by omega)
  have cmp : IntOp.taken (AluOp.apply (.setp .gt 64 false)
      [k.value,scaled 1 (cvt (minus 63 v.scale))]) = decide (2^(63-v.scale) < k.value) := by
    rw [Sample.diff_eq (by decide) a,cvt_eq (by omega),oneShift (by omega),
      gtU_eq l (by omega),taken_bit]
  split
  · rename_i big
    have take := congrArg some (cmp.trans (decide_eq_true big))
    refine through (path:=.block 6 [] (.branch true .stop)) (d.code t) ?_
    exact path%[6,take,rfl,rfl,kept% 31]
  · rename_i small
    have take := congrArg some (cmp.trans (decide_eq_false small))
    refine through (path:=.block 6 [] (.branch false .stop)) (d.code t) ?_
    exact path%[6,take,rfl,rfl,kept% 33]

theorem readZero (v : Input) (i : ℕ) (c : Cursor) : v.read i c 0 = ⟨0,c,true⟩ := by
  simp [Input.read,Cursor.after,Cursor.take,Nat.mod_one]

theorem rawRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (k : Draw) (ok : k.cur.Valid v.words) :
    Through P t R W M (rawStart v L i j k) M
      (rawEnd v L i j k (v.read i k.cur v.scale)) := by
  have := h.scale
  have l : v.scale ≤ 64 := by omega
  have cmp := (congrArg IntOp.taken (eq32_eq (by omega : v.scale < 2^32)
    (by decide : 0 < 2^32))).trans (taken_bit _)
  by_cases a : v.scale = 0
  · have take := congrArg some (cmp.trans (decide_eq_true a))
    rw [a,readZero]
    simp only [rawEnd,Bool.and_true]
    refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
    exact path%[4,take,rfl,rfl,kept% 34]
  have bits := congrArg some (cmp.trans (decide_eq_false a))
  have test := short ok l
  have m : shr 18446744073709551615 (cvt (minus 64 v.scale)) = 2^v.scale-1 := by
    rw [Sample.diff_eq (by decide) l,cvt_eq (by omega),shrMask l]
  by_cases lt : k.cur.avail < v.scale
  · have take := congrArg some (test.trans (decide_eq_true lt))
    have emp := zero64 (left_lt h k.cur)
    by_cases z : k.cur.left v.words = 0
    · have last := congrArg some (emp.trans (decide_eq_true z))
      rw [read_empty v i lt z]
      simp only [rawEnd,Bool.and_false]
      refine through (path:=.block 4 [] (.branch false (.block 1 [] (.branch true (.block 4 []
        (.branch true .stop)))))) (d.code t) ?_
      exact path%[4,bits,1,take,4,last,rfl,rfl,rfl,rfl,congrArg some z.symm,kept% 31]
    · have last := congrArg some (emp.trans (decide_eq_false z))
      obtain ⟨load,e,address,left,avail,buf,success⟩ := refill h d hi access ok l lt z (t:=t)
      have value := congrArg some ((congrArg (mask _) m).trans e)
      simp only [rawEnd,success,Bool.and_true]
      refine through (path:=.block 4 [] (.branch false (.block 1 [] (.branch true (.block 4 []
        (.branch false (.block 12 [.load (v.xs i k.cur.used)] (.branch true (.block 8 []
        .stop))))))))) (d.code t) ?_
      exact path%[4,bits,1,take,4,last,2,load,9,rfl,8,rfl,rfl,value,rfl,congrArg some left,
        congrArg some address,congrArg some avail,congrArg some buf,kept% 28]
  · have take := congrArg some (test.trans (decide_eq_false lt))
    obtain ⟨e,used,avail,buf,success⟩ := buffered v i ok l lt
    have value := congrArg some ((congrArg (mask _) m).trans e)
    have address := congrArg some (congrArg (atWord L.coinsAddr i v.words) used)
    have left := congrArg some (congrArg (v.words - ·) used)
    simp only [rawEnd,success,Bool.and_true]
    refine through (path:=.block 4 [] (.branch false (.block 1 [] (.branch false (.branch true
      (.block 11 [] .stop)))))) (d.code t) ?_
    exact path%[4,bits,1,take,rfl,11,rfl,rfl,value,rfl,left,address,congrArg some avail,
      congrArg some buf,kept% 28]

theorem magRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (k : Draw) (ok : k.cur.Valid v.words)
    (b : k.value ≤ 2^(63-v.scale)) (geo : ¬v.box = true) :
    Through P t R W M (rawStart v L i j k) M
      (signStart v L i j k.value (v.magnitude i k)) := by
  refine (rawRun h d hi access j k ok).chain ?_
  have l := (magnitude_ok h i ok b).2
  rw [Input.magnitude,ite_eq_right geo] at l ⊢
  have e : plus (v.read i k.cur v.scale).value (scaled k.value v.scale) =
      (v.read i k.cur v.scale).value+k.value*2^v.scale := by
    rw [plus_eq,scaled_eq (h.scale.trans (by decide))]
    unfold base
    rw [Nat.add_mod_mod,Nat.mod_eq_of_lt l]
  refine through (path:=.block 4 [] .stop) (d.code t) ?_
  exact path%[4,rfl,rfl,congrArg some e,kept% 33]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
