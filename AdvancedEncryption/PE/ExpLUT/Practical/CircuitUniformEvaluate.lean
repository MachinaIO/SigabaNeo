import PE.ExpLUT.Practical.CircuitUniformRoute

/-! Execute the branching program for a fixed number of layers. A depth
comparison retains the previous matrix after the last active layer. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

variable {K : S → PK p} {C : S → CT p} {A : S → Pair p} {F : S → BP p}

def entry (p : Params) (e u z : ℕ) (later : Bool) : R p :=
  let t := group p e * (2*p.n-u)
  if later then mono (t+z) (p.W : ZMod p.q)⁻¹
  else mono t ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹)

def layer (F : BP p) (i : Fin p.tMax) (e : ℕ) : Mat p :=
  let v := ∑ u : Fin p.W,
    entry p e u ((fields F).2.2 i u) (decide (i.val+1 < F.depth))
  fun r j => negacyclicMul v (gad p r j)

def weighted (Y : Fin p.W → Pair p) (F : BP p) (i : Fin p.tMax) : Pair p :=
  (fun r j => ∑ e, product p (Y e).1 (layer F i e) r j,
    fun j => ∑ e, product p (fun _ => (Y e).2) (layer F i e) 0 j)

def updateAt (K : PK p) (C : CT p) (F : BP p) (A : Pair p) (i : Fin p.tMax) :=
  let B := multiply K C ((fields F).2.1 i) A
  weighted (fun e => route K C B e) F i

def tick (K : PK p) (C : CT p) (F : BP p) (A : Pair p) (i : ℕ) :=
  if hi : i < p.tMax then
    if i < F.depth then updateAt K C F A ⟨i,hi⟩ else A
  else A

def start (K : PK p) (C : CT p) : Pair p := ((toPublic K).init,atD C.2.2.1)

theorem layer_eq (F : BP p) (i : Fin F.depth) (e : ℕ) :
    layer F ⟨i.val,i.isLt.trans_le F.bound⟩ e = lut F i e := by
  funext r j
  simp only [layer,lut]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases hi : i.val+1 = F.depth
  · simp [entry,fields,i.isLt,BP.lookup,u.isLt,hi]
  · have hl : i.val+1 < F.depth := by have := i.isLt; omega
    simp [entry,fields,i.isLt,BP.lookup,u.isLt,hi,hl]

theorem unroll (K : PK p) (C : CT p) (F : BP p) :
    (List.range p.tMax).foldl (tick K C F) (start K C) = evaluate K C F := by
  have tail (l : List ℕ) (a : Pair p) (hl : ∀ i ∈ l, F.depth ≤ i) :
      l.foldl (tick K C F) a = a := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
      have hi := hl i (by simp)
      unfold tick
      split <;> simp [not_lt_of_ge hi]
  have map : (List.finRange F.depth).map Fin.val = List.range F.depth := by
    apply List.ext_getElem <;> simp
  have eq : List.range p.tMax = List.range F.depth ++ (List.range (p.tMax-F.depth)).map (fun i => F.depth+i) := by
    simpa only [Nat.add_sub_of_le F.bound] using @List.range_add F.depth (p.tMax-F.depth)
  rw [eq,List.foldl_append,tail _ _ (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.le_add_right _ _),←map,List.foldl_map]
  unfold evaluate
  congr 1
  funext A i
  have hi := i.isLt.trans_le F.bound
  simp only [tick,dite_eq_left hi,ite_eq_left i.isLt,updateAt,weighted,
    layer_eq]
  simp [fields,i.isLt]

def cmpCost (p : Params) := (p.tMax+1)*4
def entryCost (p : Params) := cmpCost p+muxP p
def layerCost (p : Params) := sumP p p.W (pickP p (p.w+1) (entryCost p))+0+timesP p
def weightCost (p : Params) :=
  let u := sumP p p.W (productP p 0 (layerCost p))
  storeCost p u u
def updateCost (p : Params) := readMix p+(p.W*(p.r*radixCost p)+weightCost p)
def maskCost (p : Params) := cmpCost p + storeCost p (muxP p) (muxP p)
def tickCost (p : Params) := updateCost p+maskCost p
def evalCost (p : Params) := storeCost p 0 0+p.tMax*tickCost p

def active (w : Program p G F) {i : ℕ} (hi : i ≤ p.tMax) :
    Σ H, Plan G H (cmpCost p) ×' Known H (fun t => decide (i < (F t).depth)) := by
  have b : p.tMax+1 < 2^(p.tMax+1) := Nat.lt_two_pow_self
  exact less (wc i) w.1 (n := p.tMax+1) (fun _ => (Nat.lt_succ_of_le hi).trans b)
    (fun t => (Nat.lt_succ_of_le (F t).bound).trans b)

def initNet (k : PublicW p G K) (c : CipherW p G C) :
    Calc G (storeCost p 0 0) (Stored p) (fun t => start (K t) (C t)) :=
  materialize (fun r j => atDefault (k.2.2.1 (if r.val = 0 then 0 else 1)) j)
    (fun j => atDefault c.2.2.1 j)

include h
def entryNet (w : Program p G F) (i : Fin p.tMax) (e u z : ℕ) :
    PolyPlan G (entryCost p) (fun t => entry p e u z (decide (i.val+1 < (F t).depth))) := by
  intro D g
  obtain ⟨_,r,x⟩ := active ((bpParser h).stable g w) i.isLt
  unfold entry
  obtain ⟨_,s,y⟩ := pMux h x
    (a := fun _ => mono (group p e*(2*p.n-u)+z) (p.W : ZMod p.q)⁻¹)
    (b := fun _ => mono (group p e*(2*p.n-u)) ((z : ZMod p.q) * (p.W : ZMod p.q)⁻¹))
    (fun _ => zc _) (fun _ => zc _)
  exact ⟨_,r.seq s,y⟩

def layerNet (w : Program p G F) (i : Fin p.tMax) (e r j : ℕ) :
    PolyPlan G (layerCost p) (fun t => layer (F t) i e r j) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  unfold layer
  apply pMul h.qBits _ (constant _)
  apply pSum h
  intro u
  exact pick h (a := fun t z => entry p e u z (decide (i.val+1 < (F t).depth)))
    (w.2.2 i u) (fun z => entryNet h w i e u z)

def weightNet {Y : S → Fin p.W → Pair p} (w : Program p G F)
    (y : Vec p.W (Stored p) G Y) (i : Fin p.tMax) :
    Calc G (weightCost p) (Stored p) (fun t => weighted (Y t) (F t) i) := by
  apply materialize
  · intro r j
    simp only [weighted]
    apply pSum h
    intro e
    exact pProduct h (fun l => (y e).top r.isLt (col l))
      (fun l => layerNet h w i e (l.val/p.tau) j)
  · intro j
    simp only [weighted]
    apply pSum h
    intro e
    exact pProduct h (fun l => (y e).low (col l))
      (fun l => layerNet h w i e (l.val/p.tau) j)

def updateNet (k : PublicW p G K) (c : CipherW p G C) (w : Program p G F)
    (x : Stored p G A) (i : Fin p.tMax) :
    Calc G (updateCost p) (Stored p) (fun t => updateAt (K t) (C t) (F t) (A t) i) := by
  apply (chooseMix h k c x (w.2.1 i)).thenDo
  intro D g b
  let Y := fun t (e : Fin p.W) => route (K t) (C t)
    (multiply (K t) (C t) ((fields (F t)).2.1 i) (A t)) e
  obtain ⟨_,r,y⟩ := vector stableStored (x := Y) (u := p.r*radixCost p)
    (fun e => routeNet h ((publicParser h).stable g k) ((cipherParser h).stable g c) b e)
  obtain ⟨_,s,z⟩ := weightNet h ((bpParser h).stable (g.trans r.sub) w) y i _ (Sub.refl _)
  exact ⟨_,r.seq s,z⟩

def maskNet {B : S → Pair p} (w : Program p G F) (x : Stored p G A)
    (y : Stored p G B) (i : Fin p.tMax) :
    Σ H, Plan G H (maskCost p) ×' Stored p H
      (fun t => if i.val < (F t).depth then B t else A t) := by
  obtain ⟨D,d,b⟩ := active w i.isLt.le
  have f : Calc D (storeCost p (muxP p) (muxP p)) (Stored p)
      (fun t => if i.val < (F t).depth then B t else A t) := by
    apply materialize
    · intro r j L l
      have a := d.sub.trans l
      simpa only [ite_apply,apply_ite Prod.fst,decide_eq_true_eq] using
        pMux h (b.inc l) (sv _ sz a (y.1 r j)) (sv _ sz a (x.1 r j))
    · intro j L l
      have a := d.sub.trans l
      simpa only [ite_apply,apply_ite Prod.snd,decide_eq_true_eq] using
        pMux h (b.inc l) (sv _ sz a (y.2 j)) (sv _ sz a (x.2 j))
  obtain ⟨_,s,z⟩ := f _ (Sub.refl _)
  exact ⟨_,d.seq s,z⟩

def tickNet (k : PublicW p G K) (c : CipherW p G C) (w : Program p G F)
    (x : Stored p G A) (i : ℕ) :
    Calc G (tickCost p) (Stored p) (fun t => tick (K t) (C t) (F t) (A t) i) := by
  by_cases hi : i < p.tMax
  · simp only [tick,dite_eq_left hi]
    apply (updateNet h k c w x ⟨i,hi⟩).thenDo
    intro D g y
    exact maskNet h ((bpParser h).stable g w) (stableStored g x) y ⟨i,hi⟩
  · simp only [tick,dite_eq_right hi]
    exact (Calc.val stableStored x).pad (Nat.zero_le _)

def evaluateNet (k : PublicW p G K) (c : CipherW p G C) (w : Program p G F) :
    Calc G (evalCost p) (Stored p) (fun t => evaluate (K t) (C t) (F t)) := by
  apply (initNet k c).thenDo
  intro D g y
  have a := foldNet (a := fun t => tick (K t) (C t) (F t)) (u := tickCost p)
    stableStored y (fun _ l _ z i => tickNet h ((publicParser h).stable (g.trans l) k)
      ((cipherParser h).stable (g.trans l) c) ((bpParser h).stable (g.trans l) w) z i)
    (List.range p.tMax)
  simp only [List.length_range,unroll] at a
  exact a D (Sub.refl _)

end
end ExpLUTSaved.Uniform.DecNet
