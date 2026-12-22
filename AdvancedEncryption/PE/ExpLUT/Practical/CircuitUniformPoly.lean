import PE.ExpLUT.Practical.CircuitUniformDigit

/-! Reusable gate combinators for coefficient arrays, automorphisms,
centered casts, monomials, and companion digit expansion. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

def Calc (G : Ctx S) (u : ℕ) (W : Ctx S → (S → α) → Type) (x : S → α) :=
  ∀ D, G ≼ₛ D → Σ H, Plan D H u ×' W H x
variable {W : Ctx S → (S → α) → Type} {V : Ctx S → (S → β) → Type}
  {x : S → α} {y : S → β}

@[macro_inline] def Calc.val (st : Stable W) (h : W G x) : Calc G 0 W x :=
  fun _ e => ⟨_,.nil,st e h⟩
@[macro_inline] def Calc.pad (h : Calc G u W x) (e : u ≤ v) : Calc G v W x := by
  intro D r
  obtain ⟨_,p,a⟩ := h D r
  exact ⟨_,p.weaken e,a⟩

@[macro_inline] def Calc.thenDo (h : Calc G u W x)
    (f : ∀ D, G ≼ₛ D → W D x → Σ H, Plan D H v ×' V H y) :
    Calc G (u+v) V y := by
  intro D e
  obtain ⟨_,p,a⟩ := h _ e
  obtain ⟨_,r,b⟩ := f _ (e.trans p.sub) a
  exact ⟨_,p.seq r,b⟩

@[macro_inline] def Calc.both (h : Calc G u W x) (a : Calc G v V y) (st : Stable W) :
    Calc G (u+v) (Both W V) (fun t => (x t,y t)) := by
  apply h.thenDo
  intro D e w
  obtain ⟨_,p,b⟩ := a _ e
  exact ⟨_,p,st p.sub w,b⟩

@[macro_inline] def Calc.vec (st : Stable W) {f : S → Fin n → α}
    (a : ∀ i, Calc G u W (fun t => f t i)) :
    Calc G (n*u) (Vec n W) f := fun _ e =>
  many (fun i K => W K (fun t => f t i)) (fun _ _ _ r w => st r w)
    (fun i _ d => a i _ (e.trans d))

abbrev PolyPlan (G : Ctx S) (u : ℕ) (x : S → Fin n → ZMod q) :=
  Calc G u (Vec n Z) x

def constant (x : Fin n → ZMod q) : PolyPlan G 0 (fun _ => x) :=
  Calc.val (sv _ sz) (fun _ => zc _)
def available {a : S → Fin n → ZMod q} (h : Vec n Z G a) : PolyPlan G 0 a :=
  Calc.val (sv _ sz) h

def atDefault {a : S → Fin r → Fin n → ZMod q} (h : Vec r (Vec n Z) G a) (i : ℕ) :
    PolyPlan G 0 (fun t => atD (a t) i) := by
  by_cases hi : i < r
  · simp only [atD,dite_eq_left hi]; exact available (h _)
  · simp only [atD,dite_eq_right hi]; exact constant _

variable [NeZero q] {a b : S → Fin n → ZMod q}

def pAdd (hq : q ≤ 2^k) (ha : PolyPlan G u a) (hb : PolyPlan G v b) :
    PolyPlan G (u+v+n*addCost k) (fun t => a t + b t) := by
  apply (ha.both hb (sv _ sz)).thenDo
  intro K _ w
  apply vector sz
  intro i _ e
  exact plus hq (sz e (w.1 i)) (sz e (w.2 i))

def subCost (k : ℕ) := mulCost k+addCost k
def pSub (hq : q ≤ 2^k) (ha : PolyPlan G u a) (hb : PolyPlan G v b) :
    PolyPlan G (u+v+n*subCost k) (fun t => a t - b t) := by
  apply (ha.both hb (sv _ sz)).thenDo
  intro K _ w
  apply vector sz
  intro i _ e
  exact minus hq (sz e (w.1 i)) (sz e (w.2 i))

def pMul (hq : q ≤ 2^k) (ha : PolyPlan G u a) (hb : PolyPlan G v b) :
    PolyPlan G (u+v+n*convCost n k) (fun t => negacyclicMul (a t) (b t)) := by
  apply (ha.both hb (sv _ sz)).thenDo
  intro K _ w
  apply vector sz
  intro i _ e
  exact conv hq (sv _ sz e w.1) (sv _ sz e w.2) i

def autCost (n k : ℕ) := n*(n*(subCost k+addCost k))
def pAut (hq : q ≤ 2^k) (ha : PolyPlan G u a) (j : ℕ) :
    PolyPlan G (u+autCost n k) (fun t => autCoeffs n j (a t)) := by
  apply ha.thenDo
  intro K _ w
  apply vector sz
  intro i L e
  unfold autCoeffs
  apply RingNet.sum hq
  intro l M r
  have part (d : ℕ) : Z M (fun t => if j*l.val%(2*n)=d then a t l else 0) := by
    by_cases h : j*l.val%(2*n)=d
    · simp only [ite_eq_left h]; exact sz (e.trans r) (w l)
    · simp only [ite_eq_right h]; exact zc 0
  exact minus hq (part _) (part _)

def transferCost (m k : ℕ) := m*modStep k + m*4 + choiceCost k + addCost k

def transfer [NeZero r] (hr : r ≤ 2^m) (hq : q ≤ 2^k)
    {x : S → ZMod r} (h : Z G x) :
    Σ H, Plan G H (transferCost m k) ×' Z H (fun t => ((x t).valMinAbs : ZMod q)) := by
  have hrp := NeZero.pos r
  obtain ⟨_,p,w⟩ := RingNet.cast hq h (zfit x hr)
  obtain ⟨_,e,y⟩ := less (wc (r/2)) (h.up p) (fun _ => by omega) (zfit x hr)
  obtain ⟨_,z,v⟩ := chooseZ hq y (zc (-(r : ZMod q))) (zc 0)
  obtain ⟨_,s,d⟩ := plus hq (w.up (e.seq z)) v
  refine ⟨_,((p.seq e).seq z).seq s,?_⟩
  convert d using 1
  funext t
  rw [ZMod.valMinAbs_def_pos]
  split <;> rename_i h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h,sub_eq_add_neg]

def selectCost (n k : ℕ) := n*(n*4+choiceCost k)
private def selectMono (hq : q ≤ 2^k) {x : S → Fin r} (h : Index G x)
    (w : ℕ) (i : Fin n) :
    Σ H, Plan G H (selectCost r k) ×' Z H (fun t => mono (w*(x t).val) (1 : ZMod q) i) := by
  let f := fun j : ℕ => mono (w*j) (1 : ZMod q) i
  have aux (l : ℕ) (hl : l ≤ r) :
      Σ H, Plan G H (l*(r*4+choiceCost k)) ×' Z H (fun t => f (min (x t).val l)) := by
    induction l with
    | zero => simp only [min_zero,zero_mul]; exact ⟨_,.nil,zc _⟩
    | succ l ih =>
      obtain ⟨_,p,w⟩ := ih (by omega)
      obtain ⟨_,a,y⟩ := less (Word.up h p) (wc (l+1))
        (n := r) (fun t => (x t).isLt.trans r.lt_two_pow_self)
        (fun _ => hl.trans_lt r.lt_two_pow_self)
      obtain ⟨_,b,z⟩ := chooseZ hq y (w.up a) (zc (f (l+1)))
      rw [Nat.succ_mul]
      refine ⟨_,p.seq (a.seq b),?_⟩
      convert z using 1
      funext t
      by_cases hx : (x t).val < l+1
      · simp [hx,min_eq_left hx.le,min_eq_left (Nat.le_of_lt_succ hx)]
      · simp [hx,min_eq_right (le_of_not_gt hx)]
  simpa only [selectCost,min_eq_left (Fin.isLt _).le] using aux r le_rfl

def shiftedCost (n r k : ℕ) := n * selectCost r k
def shifted (hq : q ≤ 2^k) {x : S → Fin r} (h : Index G x) (w : ℕ) :
    PolyPlan G (shiftedCost n r k) (fun t => mono (n := n) (w*(x t).val) (1 : ZMod q)) := by
  intro D e
  apply vector sz
  intro i K g
  exact selectMono hq (si (e.trans g) h) w i

def message (hq : q ≤ 2^k) {x : Sig S} (h : Known G x) :
    PolyPlan G (n*choiceCost k) (fun t => mono (n := n) 0 (payload q (x t))) := by
  intro D e
  apply vector sz
  intro i K g
  obtain ⟨_,p,w⟩ := chooseZ hq (h.inc (e.trans g))
    (zc (mono (n := n) 0 (payload q true) i)) (zc (mono 0 (payload q false) i))
  refine ⟨_,p,?_⟩
  convert w using 1
  funext t
  cases x t <;> rfl

variable {p : Params} (h : FinitePE.Fits p)
include h

def secretPlan {s : S → Big p} (hs : Vec p.n Z G s) :
    PolyPlan G (p.n*transferCost (SetupNet.large p) (SetupNet.small p))
      (fun t => secret p (s t)) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  let : NeZero p.q := ⟨h.hq.ne'⟩
  intro D e
  apply vector sz
  intro i K g
  exact transfer h.QBits h.qBits (sz (e.trans g) (hs i))

def wideDigitCost (p : Params) := p.n*(digitCost (SetupNet.small p) (SetupNet.large p)
  + mulCost (SetupNet.large p))

def wideDigit {a : S → R p} (ha : PolyPlan G u a) (d : ℕ) :
    PolyPlan G (u+wideDigitCost p) (fun t i => (p.p : ZMod p.Q) *
      (digit p d (a t) i : ZMod p.Q)) := by
  let : NeZero p.Q := ⟨h.hQ.ne'⟩
  apply ha.thenDo
  intro K _ w
  apply vector sz
  intro i _ e
  obtain ⟨_,r,v⟩ := digitNet h h.QBits (sv _ sz e w) d i
  obtain ⟨_,l,z⟩ := times h.QBits (zc (p.p : ZMod p.Q)) v
  exact ⟨_,r.seq l,z⟩

end
end ExpLUTSaved.Uniform.EncNet
