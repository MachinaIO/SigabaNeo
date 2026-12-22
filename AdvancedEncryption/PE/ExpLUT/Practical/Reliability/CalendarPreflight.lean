import PE.ExpLUT.Practical.Reliability.CalendarBank

/-! The eager null-destination checks test every deferred public draw and error, in physical lane order. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Preflight
open CalendarTape.Uniform
set_option maxRecDepth 2600

theorem all {ι α : Type} [Fintype ι] (f : ι → Option α) :
    (gather f).isSome ↔ ∀ i, (f i).isSome := by
  rw [gather]
  split <;> simp_all

/-- The producer and its preflight reserve the same individual
words. A preflight discards the residue, including at its last lane. -/
def order (n m : ℕ) : Fin n × Fin m × Fin calendar.n ≃ Fin (n*(m*calendar.n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem offset {n m : ℕ} (i : Fin n) (a : Fin m) (k : Fin calendar.n) :
    (order n m (i,a,k)).val = (i.val*m+a.val)*32768+k.val := by
  change k.val + 32768*a.val + (m*32768)*i.val = _
  ring

theorem tower {n m : ℕ} (i : Fin n) (a : Fin m) (k : Fin calendar.n) :
    (order n m (i,a,k)).val / 32768 % m = a.val := by
  rw [offset, Nat.mul_comm (i.val*m+a.val), Nat.mul_add_div (by decide : 0 < 32768)]
  have hk : k.val < 32768 := k.isLt
  rw [Nat.div_eq_of_lt hk,Nat.add_zero,Nat.mul_comm, Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt a.isLt]

def uniform (l : List Packet) (base n : ℕ) (qs : List ℕ) :=
  (Batch.indexed (order n qs.length)
    (fun t u =>
      let i := order n qs.length t
      (attempt (atWord l (base+i.val*128) u) (UInt64.ofNat (qs.get t.2.1))).map UInt32.toNat)
    (fun _ => some ())).isSome

theorem uniform_iff (l : List Packet) (base n M : ℕ) (qs : List ℕ) :
    uniform l base n qs ↔ ∀ i : Fin n,
      (Load.publicPoly l (base+i.val*(qs.length*32768*128)) M qs).isSome := by
  have h (x : Option ℕ) : (x.bind (fun _ => some ())).isSome = x.isSome := by
    cases x <;> rfl
  have h' {α β : Type} (x : Option α) (f : α → β) :
      (x.bind fun a => some (f a)).isSome = x.isSome := by cases x <;> rfl
  simp only [uniform,Batch.indexed_eq,all,Prod.forall,offset,h,Load.publicPoly,
    bind,pure,h',Load.residueAt]
  refine forall_congr' fun i => ?_
  refine forall_congr' fun a => ?_
  refine forall_congr' fun k => ?_
  rw [show base+((i.val*qs.length+a.val)*32768+k.val)*128 =
    base+i.val*(qs.length*32768*128)+(a.val*32768+k.val)*128 by ring]

/-- The null destination of validateErrors still checks each cutoff. -/
def errorsOK (l : List Packet) :=
  (Batch.gaussian (finProdFinEquiv (m := 118376) (n := calendar.n))
    (fun _ => Shape.noiseParams calendar.sigmaChi) l
    (fun i => errors+(i.1.val*32768+i.2.val)*384)
    (fun z => if Cursor.outside calendar.errorCutoff z then none else some ())).isSome

theorem discard (M : ℕ) (v : Option ℤ) :
    (v.bind (fun z => if Cursor.outside calendar.errorCutoff z then none else some ())).isSome =
    (v.bind (Queued.cutoff M (some calendar.errorCutoff))).isSome := by
  cases v with
  | none => rfl
  | some z =>
    simp only [Option.bind_some,Queued.cutoff,Option.any_some,decide_eq_true_eq]
    split <;> rfl

theorem errors_iff (l : List Packet) (M : ℕ) :
    errorsOK l ↔ ∀ i : Fin 118376, (Load.sampleError l M i.val).isSome := by
  simp only [errorsOK,Batch.gaussian_eq,all,Prod.forall,discard M,
    Load.sampleError,← Queued.noise_eq,Queued.noiseDraw]
  refine forall_congr' fun i => ?_
  refine forall_congr' fun k => ?_
  rw [show errors+(i.val*32768+k.val)*384 = errors+i.val*noise+k.val*384 by
    unfold noise gaussianWords; ring]

#print axioms tower
#print axioms uniform_iff
#print axioms errors_iff
end Preflight

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
