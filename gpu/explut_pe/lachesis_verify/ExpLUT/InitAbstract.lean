import ExpLUT.InitStrip
import ExpLUT.InitLocalStore

/-! Data-independent specialization of integer PTX. Pointer offsets are
relative to the argument, with 64-bit wrap, and carry no information about
its value. A nonzero residue is needed only at an actual remainder. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

inductive Bank where
  | cfg | pk | third | fourth
  deriving DecidableEq, Repr

def Bank.base (p : Args) : Bank → Nat
  | .cfg => p.cfg
  | .pk => p.pk
  | .third => p.third
  | .fourth => p.fourth

inductive Tag where
  | num (n : Nat)
  | ptr (b : Bank) (off : Nat)
  | nz
  | data
  deriving DecidableEq, Repr

def Holds (p : Args) : Tag → Nat → Prop
  | .num k, v => v = k
  | .ptr b off, v => v = (b.base p + off)%B
  | .nz, v => v%B ≠ 0
  | .data, _ => True

def Tag.num? : Tag → Option Nat
  | .num n => some n
  | _ => none

def total : AluOp → Bool
  | .mov | .selp | .add _ | .sub _ | .mulLo _ | .mulHi .. | .mulWide .. | .madLo _
  | .max .. | .cvt .. | .setp .. | .bfind .. | .brev _ | .neg 32 | .neg 64
  | .shl _ | .shr .. | .and _ | .or _ | .xor _ => true
  | _ => false

theorem total_ok {op : AluOp} (h : total op) (vs : List Nat) :
    op.unspec vs = none := by
  cases op <;> try rfl
  all_goals try contradiction
  rename_i w
  unfold total at h
  split at h <;> first | contradiction | rename_i e; injection e with e; subst w; rfl

def numerals (op : AluOp) (ts : List Tag) : Tag :=
  match ts.mapM Tag.num? with
  | some xs => .num (op.apply xs)
  | none => .data

def special (op : AluOp) (ts : List Tag) : Tag :=
  match op, ts with
  | .mov, [t] => t
  | .add 64, [.ptr b off,.num y] | .add 64, [.num y,.ptr b off] => .ptr b ((off+y)%B)
  | .selp, [x,y,.num v] => if v = 0 then y else x
  | _,_ => numerals op ts

def safe (op : AluOp) (ts : List Tag) : Bool :=
  total op || match op, ts with
    | .bfi 64, [_,_,.num 1,.num 63] => true
    | .rem 64 false, [_,.nz] => true
    | _ , _ => false

variable {p : Args} {ts : List Tag} {vs : List Nat} {op : AluOp}

theorem safe_ok (h : safe op ts) (rel : List.Forall₂ (Holds p) ts vs) :
    op.unspec vs = none := by
  unfold safe at h
  rw [Bool.or_eq_true] at h
  rcases h with ok|ok
  · exact total_ok ok _
  split at ok
  · cases rel with | cons _ h =>
      cases h with | cons _ h =>
        cases h with | cons p1 h =>
          cases h with | cons p2 h =>
            cases h
            simp only [Holds] at p1 p2
            subst_vars
            rfl
  · cases rel with | cons _ h =>
      cases h with | cons hz h =>
        cases h
        simp only [Holds,B] at hz
        simp only [AluOp.unspec,ite_eq_right hz]
  · contradiction

theorem num_all (rel : List.Forall₂ (Holds p) ts vs) {xs : List Nat}
    (eq : ts.mapM Tag.num? = some xs) : vs = xs := by
  induction rel generalizing xs with
  | nil => simpa using eq
  | cons h _ ih =>
    rename_i a b l₁ l₂ hrel
    cases a <;> simp [Tag.num?] at eq
    cases q : l₁.mapM Tag.num? with
    | none => simp [q] at eq
    | some ys =>
      simp [q] at eq
      rw [← eq,ih q,show b = _ from h]

theorem special_ok (rel : List.Forall₂ (Holds p) ts vs) :
    Holds p (special op ts) (op.apply vs) := by
  unfold special
  split
  · cases rel with | cons h rest => cases rest; exact h
  · cases rel with | cons h rest =>
      cases rest with | cons g rest =>
        cases rest
        simp only [Holds] at h g ⊢
        subst_vars
        change ((_ % B + _) % B) = _
        rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  · cases rel with | cons h rest =>
      cases rest with | cons g rest =>
        cases rest
        simp only [Holds] at h g ⊢
        subst_vars
        change ((_ + _ % B) % B) = _
        rw [Nat.add_mod_mod,Nat.add_mod_mod,Nat.add_comm,Nat.add_assoc]
  · cases rel with | cons hx rest =>
      cases rest with | cons hy rest =>
        cases rest with | cons h rest =>
          cases rest
          simp only [Holds] at h
          subst_vars
          simp only [AluOp.apply]
          split <;> assumption
  · unfold numerals
    split
    next eq => rw [num_all rel eq];rfl
    trivial

abbrev Tags := Array (Option Tag)
def get (a : Tags) (d : Nat) := a[d]?.join
def operand (a : Tags) : Src Reg → Option Tag
  | .reg d => get a d
  | .imm n => some (.num n)
  | _ => none

def Regs (p : Args) (a : Tags) (r : RF) :=
  ∀ d t, get a d = some t → ∃ x, r d = some x ∧ Holds p t x

theorem sources {a : Tags} {r : RF} (h : Regs p a r) (src : List (Src Reg))
    (eq : src.mapM (operand a) = some ts) :
    ∃ xs, src.mapM (arg r) = some xs ∧ List.Forall₂ (Holds p) ts xs := by
  induction src generalizing ts with
  | nil => simp at eq; subst ts; exact ⟨[],rfl,.nil⟩
  | cons s ss ih =>
    cases ht : operand a s with
    | none => simp [ht] at eq
    | some t =>
     cases hu : ss.mapM (operand a) with
     | none => simp [hu,ht] at eq
     | some us =>
      simp [ht,hu] at eq
      subst ts
      obtain ⟨xs,hx,rel⟩ := ih hu
      have one : ∃ x, arg r s = some x ∧ Holds p t x := by
        cases s <;> simp [operand] at ht
        · exact h _ t ht
        · subst t; exact ⟨_,rfl,rfl⟩
      obtain ⟨x,hx',hy⟩ := one
      exact ⟨x::xs,by simp [hx',hx],.cons hy rel⟩

theorem set {a : Tags} {r : RF} {i x : Nat} {t : Tag}
    (h : Regs p a r) (ok : Holds p t x) :
    Regs p (a.setIfInBounds i (some t)) (put r i x) := by
  intro d s eq
  unfold get at eq
  rw [Array.getElem?_setIfInBounds] at eq
  split at eq
  next hj =>
    split at eq <;> simp at eq
    subst s
    exact ⟨x,by simp [put,hj],ok⟩
  next hj =>
    obtain ⟨y,hy,hs⟩ := h _ _ eq
    refine ⟨y,?_,hs⟩
    simp [put,show d ≠ i by omega,hy]

end Verify
end ExpLUT.InitPTX
