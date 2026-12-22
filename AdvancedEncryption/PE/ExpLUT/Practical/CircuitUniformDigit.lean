import PE.ExpLUT.Practical.CircuitUniformInput

/-! Signed nearest-even gadget digits. The positive bias is divisible by
twice the radix at every remaining step, so both low bits and parity of the
quotient are preserved. The same construction serves either output ring. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2500
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

def choiceCost (k : ℕ) := k*3
def chooseZ [NeZero q] (hq : q ≤ 2^k) {a : Sig S} {f g : S → ZMod q}
    (w : Known G a) (x : Z G f) (y : Z G g) :
    Σ H, Plan G H (choiceCost k) ×' Z H (fun t => if a t then f t else g t) := by
  obtain ⟨_,p,h⟩ := mux w x y (zfit f hq) (zfit g hq)
  refine ⟨_,p,?_⟩
  simpa only [Z,apply_ite ZMod.val] using h

def upBit (b u : ℕ) := decide (b < 2*(u%b)+(u/b)%2)
def next (b u : ℕ) := u/b+(upBit b u).toNat
def nextZ (b : ℕ) (x : ℤ) := (x-step b x)/b
def bias (b d : ℕ) := 2^32 * b^d

private theorem step_math {b u d : ℕ} {x : ℤ} (hb : 2 ≤ b)
    (e : (u : ℤ) = x+bias b (d+1)) :
    step b x = ((u%b : ℕ) : ℤ) - (if upBit b u then (b : ℤ) else 0) ∧
      (next b u : ℤ) = nextZ b x + bias b d := by
  have hn : (b : ℤ) ≠ 0 := by omega
  have h : (u : ℤ) = x + (bias b d : ℤ)*b := by
    rw [e,bias,pow_succ b,← Nat.mul_assoc,Nat.cast_mul]; rfl
  have r : ((u%b : ℕ) : ℤ) = x%b := by rw [Int.natCast_emod,h,Int.add_mul_emod_self_right]
  have a : ((u/b : ℕ) : ℤ) = x/b + bias b d := by
    rw [Int.natCast_ediv,h,Int.add_mul_ediv_right _ _ hn]
  have z : (((u/b)%2 : ℕ) : ℤ) = (x/b)%2 := by
    have e2 : (bias b d : ℤ) = (2^31 * (b:ℤ)^d)*2 := by
      unfold bias; push_cast; ring
    rw [Int.natCast_emod,a,e2]
    change (x / b + _ * 2) % 2 = _
    rw [Int.add_mul_emod_self_right]
  have rem := Int.emod_add_ediv_mul x b
  have aux : upBit b u = true ↔ 2*(x%b) > (b:ℤ) ∨
      (2*(x%b) = (b:ℤ) ∧ (x/b)%2 = 1) := by
    simp only [upBit,decide_eq_true_eq]
    omega
  unfold nextZ next step
  dsimp only
  rw [Int.natCast_add,a]
  by_cases hu : upBit b u
  · rw [ite_eq_left (aux.mp hu),ite_eq_left hu,hu]
    have eq : x - (x%b - b) = 0 + (x/b + 1)*b := by linear_combination -rem
    rw [eq,Int.add_mul_ediv_right _ _ hn]
    simp only [Bool.toNat_true,Int.natCast_one,Int.zero_ediv]
    omega
  · rw [ite_eq_right (mt aux.mpr hu),ite_eq_right hu, Bool.eq_false_iff.mpr hu]
    have eq : x - x%b = 0 + (x/b)*b := by omega
    rw [eq,Int.add_mul_ediv_right _ _ hn]
    simp only [Bool.toNat_false,Int.natCast_zero,Int.zero_ediv]
    omega

def bitCost := 34*5 + 34*4
def roundCost := bitCost+3+2100*5
variable {b : ℕ} {f : S → ℕ}

def bitNet (e : b = 2^r) (hu : b < 2^32) (w : Word G f) :
    Σ H, Plan G H bitCost ×' Known H (fun t => upBit b (f t)) := by
  subst b
  have hs : Net.Fits (fun t => 2^1*(f t%2^r)+(f t/2^r)%2^1) 34 := by
    intro t
    have := Nat.mod_lt (f t) (by positivity : 0 < 2^r)
    dsimp only
    rw [pow_one]
    omega
  obtain ⟨_,p,a⟩ := Net.add ((w.low r).shl 1) ((w.shr r).low 1) hs
  obtain ⟨_,v,k⟩ := less (wc (2^r)) a (fun _ => by omega) hs
  exact ⟨_,p.seq v,k⟩

def roundNet (e : b = 2^r) (hb : 2 ≤ b) (hu : b < 2^32)
    (w : Word G f) (hf : Net.Fits f 2100) :
    Σ H, Plan G H roundCost ×' Word H (fun t => next b (f t)) ×'
      Net.Fits (fun t => next b (f t)) 2100 := by
  obtain ⟨_,p,a⟩ := bitNet e hu w
  obtain ⟨L,v,c⟩ := mux a (wc 1) (wc 0) (n := 1) (fun _ => by decide) (fun _ => by decide)
  have h : Net.Fits (fun t => next b (f t)) 2100 := by
    intro t
    have hh : f t/b ≤ f t/2 := Nat.div_le_div_left hb (by decide)
    have := hf t
    dsimp only [next]
    cases upBit b (f t) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hc : Word L (fun t => (upBit b (f t)).toNat) := by
    convert c using 1
    funext t; cases upBit b (f t) <;> rfl
  have x : Word G (fun t => f t / b) := e.symm ▸ w.shr r
  obtain ⟨_,s,o⟩ := Net.add (x.up (p.seq v)) hc h
  exact ⟨_,(p.seq v).seq s,o,h⟩

private def iteration (e : b = 2^r) (hb : 2 ≤ b) (hu : b < 2^32)
    (d : ℕ) (w : Word G f) (hf : Net.Fits f 2100) {x : S → ℤ}
    (he : ∀ t, (f t : ℤ) = x t + bias b (d+1)) :
    Σ H, Plan G H (d*roundCost) ×' Σ y, Word H y ×' ∀ t,
      (y t : ℤ) = ((nextZ b)^[d] (x t)) + bias b 1 := by
  induction d generalizing G f x with
  | zero => rw [zero_mul]; exact ⟨_,.nil,f,w,he⟩
  | succ d ih =>
    obtain ⟨_,p,a,h⟩ := roundNet e hb hu w hf
    obtain ⟨_,v,y,z,j⟩ := ih a h (x := fun t => nextZ b (x t))
      (fun t => (step_math hb (he t)).2)
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨_,p.seq v,y,z,fun t => by rw [Function.iterate_succ_apply]; exact j t⟩

def centerCost (k : ℕ) := k*modStep 32 + 32*4 + 2100*3 + 2100*5

def centerNet (w : Word G f) (hf : Net.Fits f k) {l d : ℕ} (hl : 0 < l)
    (hl' : l < 2^31) (hd : d ≤ 62) (hb : 2 ≤ b) (hu : b < 2^32) :
    Σ H, Plan G H (centerCost k) ×' Σ y, Word H y ×' Net.Fits y 2100 ×'
      ∀ t, (y t : ℤ) = ((f t : ZMod l).valMinAbs) + bias b (d+1) := by
  let : NeZero l := ⟨hl.ne'⟩
  let M := bias b (d+1)
  have hm : 2^32 ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
  have hM : M ≤ 2^2099 := calc
    _ ≤ 2^32 * (2^32)^63 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu.le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega)))
    _ ≤ _ := by decide
  obtain ⟨_,p,a⟩ := reduce l hl (by omega : l ≤ 2^32) w hf
  obtain ⟨_,v,c⟩ := less (wc (l/2)) a (n := 32) (fun _ => by omega)
    (fun t => (Nat.mod_lt _ hl).trans (by omega))
  obtain ⟨_,s,z⟩ := mux c (wc (M-l)) (wc M) (n := 2100)
    (fun _ => by omega) (fun _ => by omega)
  let y := fun t => f t % l + if decide (l/2 < f t % l) then M-l else M
  have hy : Net.Fits y 2100 := by
    intro t; have := Nat.mod_lt (f t) hl
    unfold y
    split <;> omega
  obtain ⟨_,u,o⟩ := Net.add (a.up (v.seq s)) z hy
  refine ⟨_,((p.seq v).seq s).seq u,y,o,hy,fun t => ?_⟩
  rw [ZMod.valMinAbs_def_pos,ZMod.val_natCast]
  change (y t : ℤ) = _ + (M:ℤ)
  unfold y
  split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega

def digitCost (k j : ℕ) := centerCost k + 62*roundCost + bitCost +
  32*modStep j + choiceCost j + addCost j

def digitNet {p : Params} (h : FinitePE.Fits p) [NeZero q] (hq : q ≤ 2^k)
    {v : S → R p} (w : Vec p.n Z G v) (d : ℕ) (i : Fin p.n) :
    Σ H, Plan G H (digitCost (SetupNet.small p) k) ×'
      Z H (fun t => (digit p d (v t) i : ZMod q)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  let l := p.qPrimes[d/p.digitsPerLimb]?.getD 1
  have limb : 0 < l ∧ l < 2^31 := by
    unfold l
    cases e : p.qPrimes[d/p.digitsPerLimb]? with
    | none => exact ⟨by decide,by decide⟩
    | some x =>
      have hx := h.alg.2.1.2.2.2.2.2.2 x (List.mem_append_left _ (List.mem_of_getElem? e))
      exact ⟨hx.1.pos,hx.2.1.trans_le (Nat.pow_le_pow_right (by decide) h.limb)⟩
  obtain ⟨hp,ht,e,_⟩ := h.alg.2.2
  have hb : 2 ≤ p.betaG := by rw [e]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hu : p.betaG < 2^32 := by rw [e]; exact Nat.pow_lt_pow_right (by decide) ht
  have hd : d % p.digitsPerLimb ≤ 62 := by
    have h1 := h.alg.2.1.2.2.2.1
    have h2 := h.limb
    have hl : 0 < p.digitsPerLimb := by
      unfold Params.digitsPerLimb
      exact Nat.div_pos (by omega) hp
    exact (Nat.mod_lt d hl).le.trans ((Nat.div_le_self _ _).trans (by omega))
  obtain ⟨_,a,y,j,fits,eq⟩ := centerNet (w i) (zfit _ h.qBits) limb.1 limb.2 hd hb hu
  obtain ⟨L,b,z,hz,ez⟩ := iteration e hb hu _ j fits eq
  obtain ⟨_,c,up⟩ := bitNet e hu hz
  have wr : Word L (fun t => z t%p.betaG) := by rw [e]; exact hz.low _
  obtain ⟨_,s,x⟩ := RingNet.cast hq (wr.up c) (n := 32)
    (fun _ => (Nat.mod_lt _ (by omega : 0 < p.betaG)).trans hu)
  obtain ⟨_,m,o⟩ := chooseZ hq (up.up s) (zc (-(p.betaG : ZMod q))) (zc 0)
  obtain ⟨_,r,w⟩ := plus hq (x.up m) o
  refine ⟨_,((((a.seq (b.weaken (Nat.mul_le_mul_right _ hd))).seq c).seq s).seq m).seq r,?_⟩
  convert w using 1
  funext t
  have E := (step_math (d := 0) hb (ez t)).1
  change (step p.betaG ((nextZ p.betaG)^[d%p.digitsPerLimb] ((v t i).val : ZMod l).valMinAbs)
    : ZMod q) = _
  rw [E,Int.cast_sub,Int.cast_natCast]
  split <;> simp [sub_eq_add_neg]

end
end ExpLUTSaved.Uniform.EncNet
