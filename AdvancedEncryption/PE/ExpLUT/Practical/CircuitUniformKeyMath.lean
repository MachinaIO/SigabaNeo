import PE.ExpLUT.Practical.CircuitUniformKeyInteger

/-! Shared signed arithmetic and conversions between centered and modular coordinates. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

variable {x y : S → ℤ} {a : S → ZMod q}
abbrev IP (G : Ctx S) (cost width : ℕ) (x : S → ℤ) := Calc G cost (I width) x
def iv (a : I k G x) : IP G 0 k x := Calc.val sti a
def ic (a : ℤ) (l : a.natAbs < 2^k) : IP G 0 k (fun _ => a) := iv (iconst a l)

def extendI (a : IP G u k x) (l : k ≤ n) : IP G u n x := by
  intro D e
  obtain ⟨_,p,w⟩ := a _ e
  exact ⟨_,p,w.expand l⟩
def negI (a : IP G u k x) : IP G u k (fun t => - x t) := by
  intro D e
  obtain ⟨_,p,w⟩ := a _ e
  exact ⟨_,p,w.flip⟩

def iAdd (a : IP G u n x) (b : IP G v m y) :
    IP G (u+v+addI (max n m)) (max n m+1) (fun t => x t + y t) := by
  apply (a.both b sti).thenDo
  intro _ _ w
  exact plusI (w.1.expand (le_max_left _ _)) (w.2.expand (le_max_right _ _))

def iSub (a : IP G u n x) (b : IP G v m y) :
    IP G (u+v+addI (max n m)) (max n m+1) (fun t => x t - y t) := by
  simp only [sub_eq_add_neg]
  exact iAdd a (negI b)

def iMul (a : IP G u n x) (b : IP G v m y) :
    IP G (u+v+mulI n m) (n+m) (fun t => x t * y t) := by
  apply (a.both b sti).thenDo
  intro _ _ w
  exact timesI w.1 w.2

def iDiv (a : IP G u n x) (b : IP G v m y) :
    IP G (u+v+quoI (max n m)) (max n m) (fun t => (x t).tdiv (y t)) := by
  apply (a.both b sti).thenDo
  intro _ _ w
  exact divideI (w.1.expand (le_max_left _ _)) (w.2.expand (le_max_right _ _))

def iLeft (a : IP G u n x) (f : ℕ) : IP G u (f+n) (fun t => x t * 2^f) := by
  intro D e
  obtain ⟨_,p,w⟩ := a _ e
  exact ⟨_,p,w.shl f⟩

def iRight (a : IP G u n x) (f : ℕ) : IP G u n (fun t => (x t).tdiv (2^f)) := by
  intro D e
  obtain ⟨_,p,w⟩ := a _ e
  exact ⟨_,p,w.shr f⟩

def iMux {c : Sig S} (w : Known G c) (a : I k G x) (b : I k G y) :
    Σ H, Plan G H (k*3+k*3) ×' I k H (fun t => if c t then x t else y t) := by
  obtain ⟨_,p,z⟩ := mux w a.pos b.pos a.p b.p
  obtain ⟨_,s,d⟩ := mux (w.up p) (a.neg.up p) (b.neg.up p) a.nbound b.nbound
  refine ⟨_,p.seq s,?_,?_,fun t => ?_⟩
  · convert z.up s using 1; funext t; split <;> rfl
  · convert d using 1; funext t; split <;> rfl
  · dsimp only; split
    · exact a.bound t
    · exact b.bound t

def sumI (r k u : ℕ) := r * (u+addI (k+r))
def ordered {β : Type} [LinearOrder β] {motive : Finset β → Type}
    (s : Finset β) (empty : motive ∅)
    (insert : ∀ i l, i ∉ l → motive l → motive (Insert.insert i l)) : motive s := by
  have go (l : List β) (h : l.Nodup) : motive l.toFinset := by
    induction l with
    | nil => simpa using empty
    | cons i l ih =>
      rw [List.toFinset_cons]
      have h' := List.nodup_cons.mp h
      exact insert _ _ (by simpa using h'.1) (ih h'.2)
  have a := go (s.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  rwa [Finset.sort_toFinset] at a

def iSum {β : Type} [LinearOrder β] {b : S → β → ℤ} (l : Finset β)
    (a : ∀ i, IP G u k (fun t => b t i)) :
    IP G (sumI l.card k u) (k+l.card) (fun t => ∑ i ∈ l, b t i) := by
  intro D e
  have aux (m : Finset β) (hm : m ⊆ l) :
      Σ H, Plan D H (m.card*(u+addI (k+l.card))) ×'
        I (k+m.card) H (fun t => ∑ i ∈ m, b t i) := by
    induction m using ordered with
    | empty =>
      simp only [Finset.sum_empty,Finset.card_empty,zero_mul]
      exact ⟨_,.nil,iconst 0 (Nat.two_pow_pos _)⟩
    | @insert i m hi ih =>
      obtain ⟨_,p,w⟩ := ih ((Finset.subset_insert _ _).trans hm)
      obtain ⟨_,r,v⟩ := a i _ (e.trans p.sub)
      have hl : k+m.card ≤ k+l.card := Nat.add_le_add_left
        (Finset.card_le_card ((Finset.subset_insert _ _).trans hm)) _
      obtain ⟨_,s,z⟩ := plusI (v.expand (Nat.le_add_right k l.card))
        ((sti r.sub w).expand hl)
      simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
      refine ⟨_,p.seq (r.seq s),z.pos,z.neg,fun t => ?_⟩
      have wf := w.bound t
      have vf := (v.bound.pad (Nat.le_add_right k m.card)) t
      dsimp only at wf vf ⊢
      rw [←Nat.add_assoc,pow_succ]
      exact (Int.natAbs_add_le _ _).trans_lt (by omega)
  exact aux l (Finset.Subset.refl _)

def iVecSum {b : S → Fin r → ℤ} (a : ∀ i, IP G u k (fun t => b t i)) :
    IP G (sumI r k u) (k+r) (fun t => ∑ i, b t i) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using iSum Finset.univ a

def fromMod (k : ℕ) := k*4+(k+1)*3+diffI (k+1)
def centerI [NeZero q] (hq : q ≤ 2^k) (w : Z G a) :
    IP G (fromMod k) (k+1) (fun t => (a t).valMinAbs) := by
  intro D e
  have z := sz e w
  have l := zfit a hq
  have hq0 := NeZero.pos q
  obtain ⟨_,p,c⟩ := less (wc (q/2)) z (fun _ => by omega) l
  have f : Fits (fun _ : S => q) (k+1) := fun _ => by dsimp; rw [pow_succ]; omega
  obtain ⟨_,s,y⟩ := mux c (wc q) (wc 0) f (fun _ => Nat.two_pow_pos _)
  have g : Fits (fun t => if decide (q/2 < (a t).val) then q else 0) (k+1) := by
    intro t; dsimp only; split
    · exact f t
    · exact Nat.two_pow_pos _
  obtain ⟨_,r,b⟩ := difference (Word.up z (p.seq s)) y (l.pad (by omega)) g
  refine ⟨_,(p.seq s).seq r,?_⟩
  convert b using 1
  funext t
  rw [ZMod.valMinAbs_def_pos]
  split <;> rename_i h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

def toMod (n k : ℕ) := n*modStep k+n*modStep k+(mulCost k+addCost k)
def castI [NeZero q] (hq : q ≤ 2^k) (w : IP G u n x) :
    Calc G (u+toMod n k) Z (fun t => (x t : ZMod q)) := by
  apply w.thenDo
  intro D _ z
  obtain ⟨_,p,a⟩ := RingNet.cast hq z.pos z.p
  obtain ⟨_,s,b⟩ := RingNet.cast hq (z.neg.up p) z.nbound
  obtain ⟨_,r,c⟩ := minus hq (a.up s) b
  refine ⟨_,(p.seq s).seq r,?_⟩
  convert c using 1
  funext t
  have eq : x t = ((x t).toNat:ℤ) - (-x t).toNat := by omega
  simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod q) eq

end
end ExpLUTSaved.Uniform.KeyNet
