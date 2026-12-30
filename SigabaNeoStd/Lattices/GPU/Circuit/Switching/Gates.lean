import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Tables

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {r : C.Input}


/-! Exact word gates for the 64-bit table operations. Neither the
polynomials nor the precomputed multipliers have to be normalized. -/

variable {t : Tables C}

namespace Gates

def product (q v w h : U64 C) := Rns.correctNet q ((v.mul w).sub ((v.high h).mul q))

def net : ButterflyOps (U64 C) :=
  ⟨fun q a b => Rns.correctNet q (a.add b),
   fun q a b => (a.sub b).add (Word.choose (a.lt b) q (.lit 0)),product⟩

theorem mul_value (q v w h : U64 C) (r : C.Input) :
    (product q v w h).value r = shoup (q.value r) (v.value r) (w.value r) (h.value r) := by
  simp only [product,Rns.value_correctNet,Word.value_sub,Word.value_mul,Word.value_high]
  rfl

theorem sub_value (q a b : U64 C) (r : C.Input) :
    (net.sub q a b).value r = Matrix.sub (q.value r) (a.value r) (b.value r) := by
  simp only [net,Word.value_add,Word.value_sub,Word.value_choose,Word.value_lt,
    decide_eq_true_eq,Word.value_lit]
  rfl

theorem add_value (q a b : U64 C) (r : C.Input) :
    (net.add q a b).value r = Matrix.add (q.value r) (a.value r) (b.value r) := by
  simp only [net,Rns.value_correctNet,Word.value_add];rfl

theorem butterfly_value {p : Param m} (ht : t.Agrees p r) (j : ℕ) (inv : Bool) (k : ℕ) (a b : U64 C) :
    let v := butterfly net (t.roots inv j) inv k a b
    ((v.1.value r),(v.2.value r)) = butterfly raw (p.tab inv j) inv k (a.value r) (b.value r) := by
  cases inv <;> simp only [butterfly,Bool.false_eq_true,↓reduceIte,ButterflyOps.product,
    add_value,sub_value,show (@net C).mul = @product C from rfl,mul_value,Tables.roots,
    ht.q,ht.limb] <;> rfl

def centered (q v : U64 C) :=
  v.share q fun a b => a.sub (Word.choose ((b.shr 1).lt a) b (.lit 0))

theorem centered_value (q v : U64 C) (r : C.Input) :
    (centered q v).value r = center (q.value r) (v.value r) := by
  simp only [centered,Word.value_share,Word.value_sub,Word.value_choose,Word.value_lt,
    RuntimeTable.half,decide_eq_true_eq,Word.value_lit,Word.value_first,Word.value_second]
  rfl

def absolute (x : U64 C) :=
  Word.choose (x.lt (Word.lit (u (2^63)))) x ((Word.lit 0).sub x)

theorem abs_value (x : U64 C) (r : C.Input) :
    (absolute x).value r = magnitude (x.value r) := by
  simp only [absolute,Word.value_choose,Word.value_lt,Word.value_lit,Word.value_sub,
    decide_eq_true_eq,magnitude,negative,toNat_ofNat_lt (show 2^63 < 2^64 by decide)]
  split_ifs <;> first | rfl | omega

def convert (q x : U64 C) :=
  x.shareThree ((absolute x).modWord q) q fun a b d =>
    Word.choose (a.lt (.lit (u (2^63)))) b
      (Word.choose (b.eq (.lit 0)) b (d.sub b))

theorem convert_value {q : U64 C} (hq : 0 < (q.value r).toNat) (x : U64 C) :
    (convert q x).value r = lift (q.value r) (x.value r) := by
  apply Word.value_shareThree_eq
  intro D z a b d ha hb hd
  simp only [Word.value_choose,Word.value_lt,Word.value_eq,ha,hb,hd,
    Word.value_sub,Word.value_lit,decide_eq_true_eq,Word.value_modWord _ _ _ hq,abs_value,
    toNat_ofNat_lt (show 2^63 < 2^64 by decide)]
  by_cases h : (x.value r).toNat < 2^63
  · have hn : ¬negative (x.value r) := Nat.not_le_of_lt h
    simp only [h,lift,hn,↓reduceIte,false_and]
  · have hn : negative (x.value r) := Nat.le_of_not_lt h
    by_cases hz : magnitude (x.value r) % q.value r = 0 <;>
      simp only [h,lift,hn,hz,↓reduceIte,true_and,ne_eq,not_true_eq_false,not_false_eq_true]

end Gates

namespace Tables

def mulGate (t : Tables C) (j k i : ℕ) (v : U64 C) :=
  Gates.product (t.q j) v (t.limb j k) (t.limb j i)

theorem Agrees.mul {p : Param m} (ht : t.Agrees p r) (j k i : ℕ) (v : U64 C) :
    (t.mulGate j k i v).value r = p.multiply j k i (v.value r) := by
  rw [mulGate,Gates.mul_value,ht.q,ht.limb,ht.limb];rfl

end Tables

namespace Dimensions

variable (p : Dimensions m)

def prepareGate (t : Tables C) (src : Wires C) (c i : ℕ) :=
  let y := src (8192*p.srcRow c + Tile.line.pos c i)
  match m with
  | .up _ => t.mulGate (p.invLimb c) 2 3 y
  | .down _ => y

def untwistGate (t : Tables C) (c i : ℕ) (v : U64 C) :=
  let j := p.invLimb c
  let k := Tile.column.pos c i
  let a := t.mulGate j (32784+k) (40976+k) v
  Gates.centered (t.q j) (match m with
    | .up _ => a
    | .down _ => t.mulGate j 4 5 a)

def twistGate (t : Tables C) (c i : ℕ) (v : U64 C) :=
  let k := Tile.column.pos c i
  t.mulGate (p.col c) (16400+k) (24592+k) (Gates.convert (t.q (p.col c)) v)

def finishGate (t : Tables C) (src quad : Wires C) (c i : ℕ) (v : U64 C) :=
  let j := p.col c
  let k := Tile.line.pos c i
  let r := p.row c
  match m with
  | .up _ => if r = j then t.mulGate j 2 3 (src (8192*r+k)) else v
  | .down add =>
    let a := src (8192*(r*(p.l+1)+j)+k)
    let num := Gates.net.add (t.q j) a (t.mulGate j 8 9 v)
    let y := t.mulGate j 6 7 num
    if add then Gates.net.add (t.q j) y (quad (8192*((r+1)*p.l+j)+k)) else y

end Dimensions

namespace Param
variable (p : Param m)

theorem prepareGate_value (ht : t.Agrees p r) (src : Wires C) (x : Data)
    (eq : ∀ i, (src i).value r = x.src i) (c i : ℕ) :
    (p.prepareGate t src c i).value r = p.prepare x c i := by
  cases m <;> simp only [Dimensions.prepareGate,prepare,ht.mul,eq]

theorem untwistGate_value (ht : t.Agrees p r) (c i : ℕ) (v : U64 C) :
    (p.untwistGate t c i v).value r = p.untwist c i (v.value r) := by
  cases m <;> simp only [Dimensions.untwistGate,untwist,Gates.centered_value,ht.q,ht.mul]

theorem twistGate_value (ht : t.Agrees p r) (c : Fin p.grid) (i : ℕ) (v : U64 C) :
    (p.twistGate t c i v).value r = p.twist c i (v.value r) := by
  have hq : 0 < ((t.q (p.col c)).value r).toNat := by rw [ht.q]; exact p.q_pos (p.col_lt c)
  rw [Dimensions.twistGate,ht.mul,Gates.convert_value hq,ht.q];rfl

theorem finishGate_value (ht : t.Agrees p r) (src quad : Wires C) (x : Data)
    (hs : ∀ i, (src i).value r = x.src i) (hq : ∀ i, (quad i).value r = x.quad i)
    (c i : ℕ) (v : U64 C) (hv : ¬p.skip c → v.value r = p.localFwd x c i) :
    (p.finishGate t src quad c i v).value r = p.result x c i := by
  cases m with
  | up =>
    by_cases h : p.row c = p.col c
    · simp only [Dimensions.finishGate,result,finish,ite_eq_left h,ht.mul,hs]
    · simp only [Dimensions.finishGate,result,finish,ite_eq_right h,hv h]
  | down add =>
    have he := hv (fun h => h.elim)
    cases add <;>
      simp only [Dimensions.finishGate,result,finish,Bool.false_eq_true,↓reduceIte,
        ht.mul,Gates.add_value,ht.q,he,hs,hq]

end Param

end SigabaNeo.Lattices.GPU.Switching
