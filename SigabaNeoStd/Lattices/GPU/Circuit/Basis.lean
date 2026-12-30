import SigabaNeoStd.Lattices.GPU.Circuit.Rns
import SigabaNeoStd.Lattices.GPU.Circuit.Conversion
import SigabaNeoStd.GPU.Controller

/-!
# Unary basis changes on coefficients

The mxx coefficient representation stores one contiguous vector per
limb. Its expansion launches one base lift for each target modulus.
Dropping the last limb launches one correction for each retained limb,
with the same last input each time. These batches do not require NTT
tables. The separate evaluation-form implementations are in Switching.
-/

namespace SigabaNeo.Lattices.GPU.Rns.Basis

open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

inductive Change where
  | expand (source : ℕ)
  | drop (last plaintext : ℕ)

namespace Change

def inputRows (count : ℕ) : Change → ℕ
  | .expand _ => 1
  | .drop _ _ => count+1

theorem pos (count : ℕ) (c : Change) : 0 < c.inputRows count := by
  cases c <;> simp [inputRows]

def valid (n q : ℕ) : Change → Prop
  | .expand s => rnsBaseLiftFits ⟨n,s,64,q,64⟩
  | .drop m t => rnsModDownLimbFits ⟨n,q,m,t,64⟩

def image : Change → Artifact
  | .expand _ => rnsBaseLiftArt
  | .drop _ _ => rnsModDownLimbArt

variable {n count : ℕ} {C : Context}

def runRow (n q count i : ℕ) (c : Change) (ok : c.valid n q)
    (a : BitVec (64*n*c.inputRows count)) : LaunchPlan (BitVec (64*n)) :=
  match c with
  | .expand s =>
    let p : RnsConvParam := ⟨n,s,64,q,64⟩
    (LaunchPlan.invoke (baseLiftGPU p ok) .lachesis (.cons ⟨Unsigned.blockAt (64*n) a 0⟩ .nil)
        ByteArray.empty rfl (baseLift_correct p ok).machine).map (fun r => (r.get .here).data)
  | .drop m t =>
    let p : RnsModDownParam := ⟨n,q,m,t,64⟩
    (LaunchPlan.invoke (modDownGPU p ok) .lachesis (.cons ⟨Unsigned.blockAt (64*n) a i⟩
        (.cons ⟨Unsigned.blockAt (64*n) a count⟩ .nil)) ByteArray.empty rfl
        (modDown_correct p ok).machine).map (fun r => (r.get .here).data)

def row (n q count i : ℕ) (c : Change)
    (a : Word C (64*n*c.inputRows count)) : Word C (64*n) :=
  match c with
  | .expand _ =>
    let v := a.slice (64*n*0) (64*n)
    Word.collect (fun k => rem (modNormParams q) (v.atWord k)) n
  | .drop m t =>
    let x := a.slice (64*n*i) (64*n)
    let y := a.slice (64*n*count) (64*n)
    Word.collect (fun k => down ⟨n,q,m,t,64⟩ (x.atWord k) (y.atWord k)) n

theorem runRow_bits (n q count i : ℕ) (c : Change) (ok : c.valid n q)
    (a : Word C (64*n*c.inputRows count)) (x : C.Input) :
    (runRow n q count i c ok (a.bits x)).eval = (row n q count i c a).bits x := by
  cases c with
  | expand s =>
    let m := modNormParams q
    change packWords n (fun k => remWord64 m.pow2s m.s m.d m.v
      (wordAt (buffer (n := n) (Unsigned.blockAt (64*n) (a.bits x) 0)) k)) =
        (Word.collect (fun k => rem m ((a.slice (64*n*0) (64*n)).atWord k)) n).bits x
    apply packWords_eq_collect
    intro k _
    rw [rem_value,Word.value_atWord,Word.bits_slice,wordAt_buffer]
    rfl
  | drop m t =>
    let p : RnsModDownParam := ⟨n,q,m,t,64⟩
    change packWords n (fun k => downWord p
      (wordAt (buffer (n := n) (Unsigned.blockAt (64*n) (a.bits x) i)) k)
      (wordAt (buffer (n := n) (Unsigned.blockAt (64*n) (a.bits x) count)) k)) =
      (Word.collect (fun k => down p ((a.slice (64*n*i) (64*n)).atWord k)
        ((a.slice (64*n*count) (64*n)).atWord k)) n).bits x
    apply packWords_eq_collect
    intro k _
    rw [down_value,Word.value_atWord,Word.value_atWord,Word.bits_slice,Word.bits_slice,
      wordAt_buffer,wordAt_buffer]
    rfl

theorem launches (n q count i : ℕ) (c : Change) (ok : c.valid n q)
    (a : BitVec (64*n*c.inputRows count)) (w : Artifact → ℕ) :
    (runRow n q count i c ok a).count w = w c.image := by
  cases c <;> rfl

end Change

structure Profile (c : Change) where
  n : ℕ
  count : ℕ
  q : Fin count → ℕ
  pos : 0 < n
  nonempty : 0 < count
  fits : ∀ i, c.valid n (q i)

variable {c : Change} (p : Profile c)

abbrev src : Width :=
  ⟨64*p.n*c.inputRows p.count,Nat.mul_pos (Nat.mul_pos (by decide) p.pos) (c.pos _)⟩
abbrev dst : Width :=
  ⟨64*p.n*p.count,Nat.mul_pos (Nat.mul_pos (by decide) p.pos) p.nonempty⟩

def title : Change → Unsigned.Title
  | .expand _ => ⟨"ExpandBasis",by decide⟩
  | .drop _ _ => ⟨"DropLimb",by decide⟩

def gates {C : Context} (a : Word C (src p).n) : Word C (dst p).n :=
  Word.collectBlocks (w := 64*p.n) (fun i => if h : i < p.count then
    Change.row p.n (p.q ⟨i,h⟩) p.count i c a else Word.constant _ 0) p.count

def changeBasis := Unsigned.oneInput (title c) (dst p) (gates p (Unsigned.input (src p)))

def changeBasisGPU : Controller [.uint (src p)] [.uint (dst p)] where
  coinBytes := 0
  program x _ := (LaunchPlan.batch fun i : Fin p.count =>
    Change.runRow p.n (p.q i) p.count i.val c (p.fits i) (x.get .here).data).map
    fun r => .cons ⟨Unsigned.pack p.count (fun i => if h : i < p.count then r ⟨i,h⟩ else 0)⟩ .nil

theorem changeBasis_launches (x : Env [.uint (src p)]) (b : ByteArray) (w : Artifact → ℕ) :
    ((changeBasisGPU p).program x b).count w = p.count * w c.image := by
  change (∑ i : Fin p.count, (Change.runRow p.n (p.q i) p.count i.val c
    (p.fits i) (x.get .here).data).count w) = _
  calc
    _ = ∑ _i : Fin p.count, w c.image := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Change.launches _ _ _ _ _ (p.fits i) _ _
    _ = _ := by simp

theorem gates_exact {C : Context} (a : Word C (src p).n) (x : C.Input) :
    Unsigned.pack (w := 64*p.n) p.count (fun i => if h : i < p.count then
      (Change.runRow p.n (p.q ⟨i,h⟩) p.count i c (p.fits ⟨i,h⟩) (a.bits x)).eval else 0) =
    (gates p a).bits x := by
  apply Unsigned.block_ext
  intro i hi
  rw [Unsigned.blockAt_pack _ _ hi,dite_eq_left hi]
  refine Eq.trans ?_ (Word.blockAt_collect (w := 64*p.n) (fun j => if h : j < p.count then
    Change.row p.n (p.q ⟨j,h⟩) p.count j c a else Word.constant _ 0) x i hi).symm
  rw [dite_eq_left hi]
  exact Change.runRow_bits _ _ _ _ _ _ _ _

theorem changeBasis_correct : (changeBasisGPU p).Correct (changeBasis p) := by
  refine ⟨rfl,?_⟩
  intro x _
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (dst p)) z) .nil)
    (gates_exact p (Unsigned.input (src p)) (x.get .here).data)

end SigabaNeo.Lattices.GPU.Rns.Basis
