import SigabaNeoStd.Lattices.GPU.Runtime.GaussianUnit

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

def attemptStart (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (c : Cursor) :=
  point 152 ([(133,j),(135,1),(136,c.left v.words)] ++ tapeRegs v L i c ++ v.regs L i)

def boxStart (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (c : Cursor) :=
  point 159 ([(135,1),(136,c.left v.words)] ++ tapeRegs v L i c ++ savedRegs v L i j none)

def lengthEnd (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (r : Draw) :=
  point 315 ([(138,r.value),(135,r.ok.toNat),(136,r.cur.left v.words)] ++
    tapeRegs v L i r.cur ++ outerRegs v L i j)

def signStart (v : Input) (L : PtxHeapLayout 0 1) (i j k : ℕ) (r : Draw) :=
  point 369 ([(127,r.value),(135,r.ok.toNat),(136,r.cur.left v.words)] ++
    tapeRegs v L i r.cur ++ [(138,k)] ++ outerRegs v L i j)

theorem geoRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words)
    (l : k+v.budget c < B) (fuel : v.budget c < f) :
    Through P t R W M (unitStart v L i j .geo k c) M
      (lengthEnd v L i j (v.geometric i k c f)) := by
  induction f generalizing c k with
  | zero => omega
  | succ f ih =>
    refine (unitRun h d hi access j .geo k ok).chain ?_
    obtain ⟨u,b⟩ := unit_ok h i ok
    have cmp := (congrArg IntOp.taken (zero16_eq b)).trans (taken_bit _)
    rw [Input.geometric];split
    · rename_i stop
      have take := congrArg some (cmp.trans (decide_eq_true stop))
      refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
      exact path%[1,take,rfl,rfl,kept% 33]
    · rename_i more
      have on := Bool.eq_true_of_not_eq_false (fun e => more (u.failed e))
      have take := congrArg some (cmp.trans (decide_eq_false more))
      have := u.strict on
      have live := congrArg some ((congrArg IntOp.taken (alive_eq (v.unit i c).ok)).trans
        ((taken_bit _).trans on))
      have add := inc (by omega : k+1 < B)
      refine Through.chain ?_ (ih u.valid (by omega : k+1+v.budget (v.unit i c).cur < B) (by omega))
      refine through (path:=.block 1 [] (.branch false (.block 4 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[1,take,4,live,rfl,rfl,congrArg some (congrArg Bool.toNat on),rfl,rfl,rfl,rfl,
        congrArg some add,kept% 27]

theorem oneShift (l : n ≤ 63) : scaled 1 n = 2^n := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) l
  rw [scaled_eq (by omega),one_mul,Nat.mod_eq_of_lt (by omega)]

theorem boxTest (h : Valid v) :
    IntOp.taken (both (ltU 64 v.bound (scaled 1 v.scale))
      (AluOp.apply (.setp .eq 64 true) [v.center%B,0])) = v.box := by
  have := h.bound
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h.scale
  rw [oneShift h.scale,ltU_eq (by omega) (by omega),eq64 (Nat.mod_lt _ (by decide)) (by decide),
    both_eq,taken_bit]
  rfl

theorem enterAttempt (h : Valid v) (d : Device v.call P L code) (i j : ℕ) (c : Cursor) :
    Through P t R W M (attemptStart v L i j c) M
      (if v.box then boxStart v L i j c else unitStart v L i j .geo 0 c) := by
  have e := congrArg some (eq64 (Nat.mod_lt v.center (by decide : 0 < B)) (by decide : 0 < B))
  split
  · rename_i box
    have take := congrArg some ((boxTest h).trans box)
    refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e,kept% 25]
  · rename_i geo
    have take := congrArg some ((boxTest h).trans (Bool.eq_false_iff.mpr geo))
    refine through (path:=.block 5 [] (.branch false (.branch true (.block 2 []
      .stop)))) (d.code t) ?_
    exact path%[5,take,rfl,2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e,kept% 25]

theorem boxRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words) :
    Through P t R W M (boxStart v L i j c) M
      (signStart v L i j 1 (v.below i (v.bound+1) c)) := by
  have := h.bound
  have cmp := zero64 (by omega : v.bound < B)
  rw [Input.below]
  split
  · rename_i one
    have take := congrArg some (cmp.trans (decide_eq_true (by omega)))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 34]
  · rename_i many
    have take := congrArg some (cmp.trans (decide_eq_false (by omega)))
    obtain ⟨nz,lim⟩ := length_width (n:=v.bound+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at nz lim
    have e : IntOp.taken (eq32 (cvt (length v.bound)) 0) = false := by
      rw [cvt_eq (by omega),eq32_eq (by omega) (by decide),taken_bit,decide_eq_false nz.ne']
    have width := congrArg some e
    have l : v.bound+1 < B := by omega
    refine Through.chain ?_ (retryRun h d hi access j ok (s:=none) (fun _ => rfl)
      (by omega) l (Nat.lt_succ_self _))
    have arg := congrArg some (congrArg Sample.cvt
      (congrArg length (Nat.add_sub_cancel v.bound 1).symm))
    refine through (path:=.block 2 [] (.branch false (.block 2 [] (.branch false (.block 3 []
      .stop))))) (d.code t) ?_
    exact path%[2,take,2,width,3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,arg,congrArg some (inc l),kept% 28]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
