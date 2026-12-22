import PE.ExpLUT.Practical.ConcreteTV
import SigabaNeoStd.Machines.RejectSample
import CslibFrontier.Probability.BitString.List

/-! Finite, fixed-address fair tapes. A rejected trial and an unused suffix
both have reserved addresses. An abort remains a value of the output law. -/
namespace AdvancedEncryption.ExpLUT.Practical.FiniteSampler
open Cslib Cslib.Probability SigabaNeo.Encode SigabaNeo.Tape.Reject
open PreimageSampling SpectralSampler BlockSampler
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

structure Draw (α : Type) where
  size : ℕ
  read : List Bool → α

namespace Draw

variable {α β : Type}

def law (d : Draw α) := (BitString.uniformList d.size).map d.read

def constant (x : α) : Draw α := ⟨0, fun _ => x⟩

def map (d : Draw α) (f : α → β) : Draw β := ⟨d.size, f ∘ d.read⟩

def thenRead (d : Draw α) (n : ℕ) (f : α → List Bool → β) : Draw β :=
  ⟨d.size + n, fun bs => f (d.read (bs.take d.size)) (bs.drop d.size)⟩

theorem law_map (d : Draw α) (f : α → β) :
    (d.map f).law = d.law.map f := (PMF.map_comp d.read (BitString.uniformList d.size) f).symm

theorem law_thenRead (d : Draw α) (n : ℕ) (f : α → List Bool → β) :
    (d.thenRead n f).law =
    d.law.bind fun a => (BitString.uniformList n).map (f a) := by
  rw [law, thenRead, law, PMF.bind_map]
  dsimp only
  rw [BitString.uniformList_add, PMF.map_bind]
  apply PMF.bind_congr_on_support
  intro u hu
  have h := BitString.length_of_mem_support_uniformList hu
  rw [PMF.map_comp]
  simp [Function.comp_def, ← h]

def attempt (d : Draw (Option α)) (n : ℕ) (f : α → List Bool → Option β) :
    Draw (Option β) := d.thenRead n fun a w => a.bind (fun x => f x w)

theorem law_attempt (d : Draw (Option α)) (n : ℕ) (f : α → List Bool → Option β) :
    (d.attempt n f).law =
      proceed d.law (fun x => (BitString.uniformList n).map (f x)) := by
  rw [attempt, law_thenRead, proceed]
  congr 1
  funext a
  cases a with
  | none => exact PMF.map_const _ _
  | some x => rfl

/-- A permutation of bit addresses can change the deterministic output on a
particular tape. This coupling preserves the full joint output law. -/
def permute (n : ℕ) (π : Equiv.Perm (Fin n)) (bs : List Bool) :=
  List.ofFn (BitString.ofList n bs ∘ π)

theorem fair_permute (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (BitString.uniformList n).map (permute n π) = BitString.uniformList n := by
  let e : BitString n ≃ BitString n := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  change (BitString.uniformList n).map (List.ofFn ∘ e ∘ BitString.ofList n) = _
  rw [← PMF.map_comp, ← PMF.map_comp, BitString.uniformList_ofList,
    PMF.uniformOfFintype_map_equiv]
  rfl

theorem coupling (d : Draw α) (π : Equiv.Perm (Fin d.size)) (gpu : List Bool → β)
    (out : α → β) (h : ∀ w, w.length = d.size → gpu w = out (d.read (permute d.size π w))) :
    (BitString.uniformList d.size).map gpu = d.law.map out := by
  unfold law
  conv_rhs => rw [← fair_permute d.size π, PMF.map_comp, PMF.map_comp]
  exact PMF.map_congr_on_support _ _ _ fun w hw =>
    h w (BitString.length_of_mem_support_uniformList hw)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rows (order : ι ≃ Fin (Fintype.card ι)) (n : ℕ) (f : ι → List Bool → Option α) : Draw (Option (ι → α)) :=
  ⟨Fintype.card ι * n, fun bs =>
    let r := BitString.block (BitString.ofList (Fintype.card ι * n) bs)
    gather fun i => f i (List.ofFn (r (order i)))⟩

theorem law_rows [Finite α] (order : ι ≃ Fin (Fintype.card ι)) (n : ℕ) (f : ι → List Bool → Option α) :
    (rows order n f).law = independent (fun i => (BitString.uniformList n).map (f i)) := by
  let e : (Fin (Fintype.card ι) → BitString n) ≃ (ι → BitString n) :=
    Equiv.arrowCongr order.symm (Equiv.refl _)
  let split := fun w => BitString.block (BitString.ofList (Fintype.card ι * n) w)
  let g := fun i => f i ∘ (@List.ofFn Bool n)
  change (BitString.uniformList (Fintype.card ι * n)).map
    (gather ∘ (fun r i => g i (r i)) ∘ e ∘ split) = _
  rw [← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp]
  unfold split
  rw [BitString.uniformList_blocks, PMF.uniformOfFintype_map_equiv, independent]
  simp only [BitString.uniformList, PMF.map_comp, PMF.pi_map, PMF.pi_uniformOfFintype]
  rfl

end Draw

def triple : FixedEnc (CDT.Block.Coins 64) (64 + (64 + 64)) :=
  (msbEnc 64).prod ((msbEnc 64).prod (msbEnc 64))

def one (t : Table) : Draw (Option ℤ) :=
  ⟨192, CDT.Block.attempt t.bins 64 ∘ Function.invFun triple.enc⟩

theorem one_law (t : Table) : (one t).law = CDT.Block.trial t.bins 64 := by
  have h := uniform_map_enc triple (by simp [CDT.Block.Coins])
  change (BitString.uniformList (64 + (64 + 64))).map
    (CDT.Block.attempt t.bins 64 ∘ Function.invFun triple.enc) = _
  rw [← h, PMF.map_comp]
  unfold CDT.Block.trial
  congr 1
  funext u
  exact congrArg (CDT.Block.attempt t.bins 64) (Function.leftInverse_invFun triple.inj u)

def retries (t : Table) : ℕ → Draw (Option ℤ)
  | 0 => .constant none
  | r+1 => (one t).thenRead (192*r) fun z w =>
      match z with
      | none => (retries t r).read w
      | some a => some a

theorem retries_size (t : Table) (r : ℕ) : (retries t r).size = 192*r := by
  cases r <;> simp [retries, Draw.constant, Draw.thenRead, one, Nat.mul_succ, add_comm]

theorem retries_law (t : Table) (r : ℕ) :
    (retries t r).law = CDT.Block.retry t.bins 64 r := by
  induction r with
  | zero => simp [retries, Draw.constant, Draw.law, CDT.Block.retry]
  | succ r ih =>
    rw [retries, Draw.law_thenRead, one_law, CDT.Block.retry]
    congr 1
    funext z
    cases z with
    | none => rw [← ih, Draw.law, retries_size]
    | some a => exact PMF.map_const _ _

def width := 192 * 128

def sample (t : Table) := (retries t 128).read

theorem sample_law (t : Table) :
    (BitString.uniformList width).map (sample t) = draw t := by
  rw [sample, draw, ← retries_law, Draw.law, retries_size]
  rfl

variable {p : Params} (I : Input p) (P : Profile p) (D : Tables p)

def steps (v : Compact.R p) : List (GPV.Event p) → Draws p → Draw (Option (Draws p))
  | [], d => .constant (some d)
  | e :: es, d =>
    Draw.attempt ⟨width, sample (D.gadget v e d)⟩ (width * es.length)
      fun z => (steps v es (GPV.write e d z)).read

theorem steps_size (v : Compact.R p) (es : List (GPV.Event p)) (d : Draws p) :
    (steps D v es d).size = width * es.length := by
  cases es <;> simp [steps, Draw.constant, Draw.attempt, Draw.thenRead, Nat.mul_add, add_comm]

theorem steps_law (v : Compact.R p) (es : List (GPV.Event p)) (d : Draws p) :
    (steps D v es d).law = gSteps D v es d := by
  induction es generalizing d with
  | nil => simp [steps, Draw.law, Draw.constant, gSteps]
  | cons e es ih =>
    rw [steps, Draw.law_attempt, gSteps]
    have h : (Draw.mk width (sample (D.gadget v e d))).law = draw (D.gadget v e d) := sample_law _
    rw [h]
    apply congrArg (proceed _)
    funext z
    rw [← ih, Draw.law, steps_size]

variable [NeZero p.q]

def coordinateOrder (p : Params) : Coordinate p ≃ Fin (Fintype.card (Coordinate p)) :=
  ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (by simp [Coordinate]))

def perturb (S : Scheme p) : Draw (Option (Column p)) :=
  let _ := S.hm
  let seeds := Draw.rows (finCongr (Fintype.card_fin S.d).symm) width fun _ : Fin S.d => Option.map (Int.cast (R := ZMod S.m)) ∘ sample D.seed
  seeds.attempt (Fintype.card (Coordinate p) * width) fun x =>
    ((Draw.rows (coordinateOrder p) width fun i : Coordinate p =>
      Option.map (Int.cast (R := ZMod p.q)) ∘ sample (D.rounding (S.transform x i))).map
      (Option.map pack)).read

theorem perturb_law (S : Scheme p) :
    (perturb D S).law = perturbation D S := by
  let _ := S.hm
  unfold perturb perturbation
  dsimp only
  rw [Draw.law_attempt, Draw.law_rows]
  simp only [← PMF.map_comp, sample_law]
  congr 1
  funext x
  change (Draw.map (Draw.rows (coordinateOrder p) width _) (Option.map pack)).law = _
  rw [Draw.law_map, Draw.law_rows]
  simp only [← PMF.map_comp, sample_law]

def column : Draw (Option (Column p)) :=
  (perturb D (scheme I P)).attempt (width * (GPV.schedule p).length) fun y =>
    let v := syndrome I y
    ((steps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun d => y + stack I.T (finish P.ok v d))).read

theorem column_law : (column I P D).law = output I P D := by
  rw [column, Draw.law_attempt, perturb_law, output]
  congr 1
  funext y
  dsimp only [Draw.map]
  rw [← PMF.map_comp, ← steps_law, Draw.law, steps_size]

theorem column_tv (h : ConcreteTV.Surrogate P) (t : ConcreteTV.Trials I P D)
    (a : ConcreteTV.Analytic I P) :
    CloseTo (column I P D).law ((ideal I P.ok).map some) (ENNReal.ofReal (ConcreteTV.bound p)) := by
  rw [column_law]
  exact ConcreteTV.full_tv I P D h t a

theorem column_exact (w : List Bool) (hw : w.length = (column I P D).size)
    {x : Column p} (hx : (column I P D).read w = some x) : row I x = I.u := by
  apply output_exact I P D
  rw [← column_law, Draw.law]
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨w, BitString.mem_support_uniformList_iff.mpr hw, hx⟩

#print axioms Draw.law_map
#print axioms Draw.law_thenRead
#print axioms Draw.law_attempt
#print axioms Draw.fair_permute
#print axioms Draw.coupling
#print axioms Draw.law_rows
#print axioms one_law
#print axioms retries_size
#print axioms retries_law
#print axioms sample_law
#print axioms steps_size
#print axioms steps_law
#print axioms perturb_law
#print axioms column_law
#print axioms column_tv
#print axioms column_exact
end
end AdvancedEncryption.ExpLUT.Practical.FiniteSampler
