import ExpLUT.InitBatch

/-! Construct the entire coefficient input directly from the given
initialized byte image. No initial register state or private data are
inputs to the theorems. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


def pack (n : Nat) (u : ByteMemory) (a : Nat) : Nat :=
  (List.range n).foldr (fun i x => ((u (a+i)).getD 0).val + 256*x) 0

theorem pack_succ (n : Nat) (u : ByteMemory) (a : Nat) :
    pack (n+1) u a = ((u a).getD 0).val + 256*pack n u (a+1) := by
  simp [pack,List.range_succ_eq_map,List.foldr_map,Nat.add_assoc,Nat.add_comm 1]

theorem pack_lt (n : Nat) (u : ByteMemory) (a : Nat) : pack n u a < 256^n := by
  induction n generalizing a with
  | zero => change 0 < 1; decide
  | succ n ih =>
    rw [pack_succ,pow_succ]
    have := ih (a+1)
    have := ((u a).getD 0).isLt
    omega

theorem unpack {n j : Nat} (u : ByteMemory) (a : Nat) (hj : j < n) :
    byteOf (pack n u a) j = (u (a+j)).getD 0 := by
  induction j generalizing n a with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pack_succ,Nat.add_zero]
      apply Fin.ext
      change (((u a).getD 0).val + 256*pack n u (a+1)) / 1 % 256 = ((u a).getD 0).val
      rw [Nat.div_one]
      have := ((u a).getD 0).isLt
      omega
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pack_succ,show a+(j+1) = (a+1)+j by omega,← ih (a+1) (by omega : j < n)]
      apply Fin.ext
      have div : (((u a).getD 0).val+256*pack n u (a+1))/256 = pack n u (a+1) := by
        have := ((u a).getD 0).isLt; omega
      simp only [byteOf,bits,Fin.val_mk,Nat.mul_succ 8 j,Nat.add_comm (8*j) 8,pow_add]
      rw [← Nat.div_div_eq_div_mul,show (2:Nat)^8 = 256 by rfl,div]

def fromBytes (p : Args) (u : ByteMemory) : Words :=
  fun b j => word u (b.base p+j)

theorem words_lt (p : Args) (u : ByteMemory) (b : Bank) (j : Nat) :
    fromBytes p u b j < B := pack_lt 8 _ _

structure Input (a : Mode) (p : Dense.Layout) (steps : Nat) (m : Bytes) : Prop where
  steps_ok : steps = 1 ∨ steps = 2
  heaps : heapOK p.heap
  fresh : Fresh m
  spaces : Spaces (context a (a.task.args p) steps 0) (a.task.args p) p.heap
  initialized : ∀ i < a.n, ∀ b u,
    let c := context a (a.task.args p) steps i
    c.valid b u → c.canRead b u → ∀ k < 8,
      (snapshot p.heap m (b.base (a.task.args p)+u+k)).isSome
  moduli : ∀ u, u%8 = 0 → u < 16*a.L →
    word (snapshot p.heap m) (p.cfg+u) ≠ 0
  programLength : a.task = .key → word (snapshot p.heap m) p.key % 2^32 = steps

def instanceOf (a : Mode) (p : Dense.Layout) (steps : Nat) (st : Stage)
    (body : Code) (fuel : Nat) (m : Bytes) : Launch :=
  ⟨a,p,steps,st,body,fuel,fromBytes (a.task.args p) (snapshot p.heap m)⟩

variable {a : Mode} {p : Dense.Layout} {steps : Nat} {m : Bytes} {st : Stage} {body : Code}
  {fuel : Nat}

theorem Input.valuation (h : Input a p steps m) :
    Valued (context a (a.task.args p) steps 0) (a.task.args p)
      (fromBytes (a.task.args p) (snapshot p.heap m)) := by
  intro b u valid
  have bound := words_lt (a.task.args p) (snapshot p.heap m) b u
  refine ⟨bound,?_,?_⟩
  · unfold role
    split
    next eq =>
      obtain ⟨rfl,up⟩ := eq
      simp only [Holds,Nat.mod_eq_of_lt bound]
      exact h.moduli u (of_decide_eq_true valid).1 up
    trivial
  · intro ht hb hz
    subst b u
    change a.task = .key at ht
    rw [(ranks (p := a.task.args p) 0 h.steps_ok).2.2 ht]
    simpa only [fromBytes,Bank.base,Task.args,ht,Nat.add_zero] using h.programLength ht

theorem Input.ready (h : Input a p steps m) {i : Nat} (hi : i < a.n) :
    (instanceOf a p steps st body fuel m).ready i m := by
  intro b u valid read k hk
  let addr := b.base (a.task.args p)+u
  let c := context a (a.task.args p) steps i
  change snapshot p.heap m (addr+k) = some (byteOf (pack 8 (snapshot p.heap m) addr) k) ∨
    c.need b u = false ∧ snapshot p.heap m (addr+k) = none
  rw [unpack _ _ hk]
  cases hv : snapshot p.heap m (addr+k) with
  | some _ => exact Or.inl rfl
  | none =>
    right
    refine ⟨?_,rfl⟩
    cases hn : c.need b u with
    | false => rfl
    | true =>
      have bad := h.initialized _ hi b u valid (Bool.and_eq_true_iff.mpr ⟨read,hn⟩) k hk
      change (snapshot _ m (addr+k)).isSome = true at bad
      rw [hv] at bad
      contradiction

end Verify
end ExpLUT.InitPTX
