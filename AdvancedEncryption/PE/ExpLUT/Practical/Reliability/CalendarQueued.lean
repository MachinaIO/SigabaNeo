import PE.ExpLUT.Practical.Reliability.CalendarFinish

/-! Terminal lane checks and tiled launches for public residues, Gaussian polynomials and five-candidate extensions. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch
variable {ι σ α β : Type} {n : ℕ}

def commit (accept : α → Option β) (f : σ → Action σ α) (x : σ) : Action σ β :=
  match f x with
  | .abort => .abort
  | .again y => .again y
  | .done z => match accept z with
    | none => .abort
    | some w => .done w

theorem commit_eq (accept : α → Option β) (f : σ → Action σ α) (fuel : ℕ) (x : σ) :
    single (commit accept f) fuel x = (single f fuel x).bind accept := by
  induction fuel generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [single,commit,single]
    cases f x with
    | abort => rfl
    | again y => exact ih y
    | done z => cases h : accept z <;> simp only [Option.bind_some,h]

variable [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)

/-- Lanes are launched in memory order and the published answer carries
the source index. The per-lane acceptance test is final, including abort. -/
def queued (fuel : ℕ) (op : ι → ℕ → Action ℕ α) (accept : ι → α → Option β) :=
  tiled fuel (fun i => commit (accept i) (op i)) (fun _ => 0) (List.ofFn e.symm)

omit [Fintype ι] [DecidableEq ι] in
theorem full (i : ι) : i ∈ List.ofFn e.symm :=
  List.mem_ofFn.mpr ⟨e i,e.symm_apply_apply i⟩

omit [Fintype ι] [DecidableEq ι] in
theorem unique : (List.ofFn e.symm).Nodup :=
  List.nodup_ofFn.mpr e.symm.injective

theorem queued_eq (fuel : ℕ) (op : ι → ℕ → Action ℕ α) (accept : ι → α → Option β) :
    queued e fuel op accept =
      gather fun i => (single (op i) fuel 0).bind (accept i) := by
  rw [queued,result _ _ _ _ (full e)]
  simp only [commit_eq]

def indexed (f : ι → ℕ → Option α) (accept : α → Option β) :=
  queued e 128 (fun i => scalar (f i)) fun _ => accept

theorem indexed_eq (f : ι → ℕ → Option α) (accept : α → Option β) :
    indexed e f accept = gather fun i => ((List.range 128).findSome? (f i)).bind accept := by
  simp only [indexed,queued_eq,uniform]

open BlockSampler.IntegerTable

def gaussian (params : ι → Parameters) (l : List Packet) (offset : ι → ℕ)
    (accept : ℤ → Option β) :=
  indexed e (fun i t => (Lookup.probe (params i) l (offset i+3*t)).join) accept

theorem gaussian_eq (params : ι → Parameters) (l : List Packet) (offset : ι → ℕ)
    (accept : ℤ → Option β) :
    gaussian e params l offset accept =
      gather fun i => (Lookup.read (params i) l (offset i) 128).bind accept := by
  rw [gaussian,indexed,queued_eq]
  simp only [scalar_at _ 0 128 rfl,seek,zero_add,Lookup.read]

/-- The five candidate path has a separate terminal transition after
an out-of-range draw. All remaining trials in that candidate are skipped. -/
def extensions (r : ℕ) (l : List Packet) :=
  queued (Equiv.refl (Fin Cursor.slotCount)) 640
    (fun i => extension Extension.long.cutoff (Cursor.fetch r l i))
    fun _ z => some (Extension.encode calendar z)

theorem extensions_eq (r : ℕ) (l : List Packet) :
    extensions r l = Cursor.physicalExtension r l := by
  rw [extensions,queued_eq]
  simp only [extension_slot,Cursor.physicalExtension]
  refine congrArg gather (funext fun i => ?_)
  cases (Cursor.tryFive r l i).join <;> rfl

#print axioms indexed_eq
#print axioms gaussian_eq
#print axioms extensions_eq
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
