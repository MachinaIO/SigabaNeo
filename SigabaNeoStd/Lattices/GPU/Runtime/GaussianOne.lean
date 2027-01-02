import SigabaNeoStd.Lattices.GPU.Runtime.GaussianMagnitude

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8400000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! The sign and the fractional Bernoulli procedure both consume
single bits, least significant first. -/
inductive OneSite where
  | sign (k x : ℕ)
  | frac (a x : ℕ) (z : Bool) (n y : ℕ)

def oneStart (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : OneSite) (c : Cursor) (ok : Bool) :=
  match s with
  | .sign k x => signStart v L i j k ⟨x,c,ok⟩
  | .frac a x z n y =>
    point 902 ([(533,ok.toNat),(136,c.left v.words)] ++ tapeRegs v L i c ++
      [(587,(limbs y).1),(586,(limbs y).2),(531,n)] ++ savedRegs v L i j (some (.frac a x z)))

def oneEnd (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (s : OneSite) (ok : Bool) (r : Draw) :=
  match s with
  | .sign k x =>
    point 391 ([(252,r.value),(251,(ok && r.ok).toNat),(248,r.cur.left v.words)] ++
      tapeRegs v L i r.cur ++ [(127,x),(138,k)] ++ outerRegs v L i j)
  | .frac a x z n y =>
    point 924 ([(593,r.value),(592,(ok && r.ok).toNat),(589,r.cur.left v.words)] ++
      tapeRegs v L i r.cur ++ [(587,(limbs y).1),(586,(limbs y).2),(531,n)] ++
      savedRegs v L i j (some (.frac a x z)))

def previous (x : ℕ) := AluOp.apply (.add 32) [x,4294967295]

theorem previous_eq (b : 0 < x) (l : x < 2^32) : previous x = x-1 := by
  change (x+4294967295)%2^32 = _
  omega

theorem oneMore (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (ok : c.Valid v.words)
    (z : c.avail = 0) (nz : c.left v.words ≠ 0) :
    let next := (v.read i c 1).cur
    let x := v.xs i c.used
    Load (P.env t) R M (.sp .global) 8 (Regs.offset (cursorAddr v L i c) 0) x ∧
    mask (join x c.buffer) 1 = (v.read i c 1).value ∧
    plus (cursorAddr v L i c) 8 = cursorAddr v L i next ∧
    plus (c.left v.words) 18446744073709551615 = next.left v.words ∧
    63 = next.avail ∧ shr x 1 = next.buffer ∧ (v.read i c 1).ok = true := by
  have a : c.avail < 1 := by omega
  have hx : v.xs i c.used < B := coin_lt ..
  obtain ⟨load,value,address,left,avail,buf,success⟩ :=
    refill h d hi access ok (by decide : 1 ≤ 64) a nz (t:=t)
  rw [z,scaled_eq (by decide),pow_zero,mul_one,Nat.mod_eq_of_lt hx] at value
  rw [z] at avail buf
  exact ⟨load,value,address,left,avail,buf,success⟩

theorem oneRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (s : OneSite) (ok : c.Valid v.words) (on : Bool) :
    Through P t R W M (oneStart v L i j s c on) M (oneEnd v L i j s on (v.read i c 1)) := by
  have := ok.avail
  have cmp := (congrArg IntOp.taken (eq32_eq (by omega : c.avail < 2^32)
    (by decide : 0 < 2^32))).trans (IntOp.taken_bit _)
  by_cases zero : c.avail = 0
  · have take := congrArg some (cmp.trans (decide_eq_true zero))
    have test := zero64 (left_lt h c)
    by_cases empty : c.left v.words = 0
    · have last := congrArg some (test.trans (decide_eq_true empty))
      rw [read_empty v i (by omega : c.avail < 1) empty]
      unfold oneEnd
      simp only [Bool.and_false]
      cases s with
      | sign k x =>
        refine through (path:=.block 1 [] (.branch true (.block 5 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[1,take,5,last,rfl,rfl,rfl,rfl,congrArg some empty.symm,rfl,
          congrArg some zero.symm,rfl,kept% 29]
      | frac a x z n y =>
        refine through (path:=.block 1 [] (.branch true (.block 5 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[1,take,5,last,rfl,rfl,rfl,rfl,congrArg some empty.symm,rfl,
          congrArg some zero.symm,rfl,kept% 35]
    · have last := congrArg some (test.trans (decide_eq_false empty))
      obtain ⟨load,value,address,left,avail,buf,success⟩ := oneMore h d hi access ok zero empty (t:=t)
      unfold oneEnd
      simp only [success,Bool.and_true]
      cases s with
      | sign k x =>
        refine through (path:=.block 1 [] (.branch true (.block 5 [] (.branch false
          (.block 10 [.load (v.xs i c.used)] .stop))))) (d.code t) ?_
        exact path%[1,take,5,last,2,load,7,rfl,rfl,congrArg some value,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 29]
      | frac a x z n y =>
        refine through (path:=.block 1 [] (.branch true (.block 5 [] (.branch false
          (.block 10 [.load (v.xs i c.used)] .stop))))) (d.code t) ?_
        exact path%[1,take,5,last,2,load,7,rfl,rfl,congrArg some value,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 35]
  · have take := congrArg some (cmp.trans (decide_eq_false zero))
    obtain ⟨value,used,avail,buf,success⟩ :=
      buffered v i ok (by decide : 1 ≤ 64) (by omega)
    have avail := (previous_eq (by omega : 0 < c.avail) (by omega)).trans
      ((sub32_eq (by omega : c.avail < 2^32) (by omega : 1 ≤ c.avail)).symm.trans avail)
    have address := congrArg some (congrArg (atWord L.coinsAddr i v.words) used)
    have left := congrArg some (congrArg (v.words - ·) used)
    unfold oneEnd
    simp only [success,Bool.and_true]
    cases s with
    | sign k x =>
      refine through (path:=.block 1 [] (.branch false (.block 3 [] (.branch true (.block 3 []
        .stop))))) (d.code t) ?_
      exact path%[1,take,3,rfl,3,rfl,rfl,congrArg some value,rfl,left,address,congrArg some avail,
        congrArg some buf,kept% 29]
    | frac a x z n y =>
      refine through (path:=.block 1 [] (.branch false (.block 3 [] (.branch true (.block 3 []
        .stop))))) (d.code t) ?_
      exact path%[1,take,3,rfl,3,rfl,rfl,congrArg some value,rfl,left,address,congrArg some avail,
        congrArg some buf,kept% 35]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
