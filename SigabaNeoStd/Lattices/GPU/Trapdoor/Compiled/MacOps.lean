import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacTag
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.GPU.PTX.Block.Straight

/-!
# Checking the multiply-accumulate schedule against PTX arithmetic

A successful lookup identifies both operands of a real instruction.
Constant columns are read from the instruction's immediate. All other
products use the low 32 bits of the source limbs.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

set_option exponentiation.threshold 512

variable {p : Shape} {d : Data p} {s : Thread}

open PtxSym.Block.Straight (find)

abbrev File := Straight.File Tag

def Tracks (d : Data p) (s : Thread) (ρ : File) :=
  ∀ r v, find ρ r = some v → s.regs r = some (value d v)

variable {ρ : File}

def factor (p : Shape) (w : ℕ) : Option ℕ :=
  p.constant.bind fun x => (List.range p.n).find? fun i => Fixed.word x i == w

theorem factor_eq (d : Data p) {w i : ℕ} (h : factor p w = some i) :
    Fixed.word d.x i = w := by
  obtain ⟨x,hx,hw⟩ := Option.bind_eq_some_iff.mp h
  simp only [Data.x,hx,Option.getD_some]
  have he := List.find?_some hw
  exact eq_of_beq he

def op (p : Shape) (ρ : File) : AluOp → List (Src Reg) → Option Tag
  | .and 64, [.reg a,.imm 4294967295] => (find ρ a).bind (lower p)
  | .shr 64 false, [.reg a,.imm 32] => (find ρ a).bind (upper p)
  | .add 64, [.reg a,.reg b] =>
    (find ρ a).bind fun u => (find ρ b).bind (plus p u)
  | .mulLo 64, [.reg a,.reg b] =>
    match p.constant,find ρ a,find ρ b with
    | none,some (.digit i),some (.digit j) => some (term i j)
    | _,some (.lhs i),some (.digit j) => some (term i j)
    | _,some (.digit j),some (.lhs i) => some (term i j)
    | _,_,_ => none
  | .mulWide 32 false, [.reg a,.imm c] =>
    match find ρ a,factor p c with
    | some (.digit j),some i => some (term i j)
    | _,_ => none
  | .cvt 32 64 false, [.reg a] =>
    match find ρ a with
    | some (.cell i j) => some (.out i j)
    | some (.old i j) => some (.old i j)
    | _ => none
  | _,_ => none

private theorem wide {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    (AluOp.mulWide 32 false).apply [a,b] = a*b := by
  have hu : a*b < 2^64 := Nat.mul_lt_mul_of_lt_of_lt (c := 2^32) (d := 2^32) ha hb
  change ((Int.ofNat (a % 2^32 * (b % 2^32)) % 2^64).toNat) = _
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  generalize a*b = q at hu ⊢
  change ((↑q : ℤ) % 2^64).toNat = q
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu)]
  exact Int.toNat_natCast q

variable {e : Env Reg Loc} {a b : Reg} {x y v : Tag}

theorem Tracks.reg (h : Tracks d s ρ) (ha : find ρ a = some x) :
    [Src.reg a].mapM (s.val e) = some [value d x] := by
  simp [List.mapM_cons,TState.val,h a _ ha]

theorem Tracks.two (h : Tracks d s ρ) (ha : find ρ a = some x) (hb : find ρ b = some y) :
    [Src.reg a,.reg b].mapM (s.val e) = some [value d x,value d y] := by
  rw [List.mapM_cons,h.reg hb,TState.val,h _ _ ha]
  rfl

theorem Tracks.imm (h : Tracks d s ρ) (ha : find ρ a = some x) (c : ℕ) :
    [Src.reg a,.imm c].mapM (s.val e) = some [value d x,c] := by
  rw [List.mapM_cons,TState.val,h _ _ ha]
  rfl

theorem Tracks.sound (h : Tracks d s ρ) (e : Env Reg Loc) {o : AluOp} {args : List (Src Reg)}
    (ok : op p ρ o args = some v) :
    ∃ vs, args.length = o.arity ∧ args.mapM (s.val e) = some vs ∧ o.unspec vs = none ∧
      o.apply vs = value d v := by
  unfold op at ok
  split at ok
  · obtain ⟨x,hx,hl⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨_,rfl,h.imm hx _,rfl,(Cutoff.low_apply _).trans (lower_eq d hl)⟩
  · obtain ⟨x,hx,hu⟩ := Option.bind_eq_some_iff.mp ok
    have u := upper_eq d hu
    exact ⟨_,rfl,h.imm hx _,rfl,(Cutoff.shr_apply u.1 (by decide)).trans u.2⟩
  · obtain ⟨x,hx,hy⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,hv⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨_,rfl,h.two hx hy,rfl,plus_eq d hv⟩
  · split at ok
    next i j hc hx hy =>
      cases ok
      refine ⟨_,rfl,h.two hx hy,rfl,?_⟩
      change (Fixed.word d.y i * Fixed.word d.y j) % 2^64 = _
      rw [term_eq,Nat.mod_eq_of_lt (term_lt _ _ _ _),Data.x,hc]
      rfl
    next i j hx hy =>
      cases ok
      refine ⟨_,rfl,h.two hx hy,rfl,?_⟩
      change (Fixed.word d.x i * Fixed.word d.y j) % 2^64 = _
      rw [term_eq,Nat.mod_eq_of_lt (term_lt _ _ _ _)]
    next j i hx hy =>
      cases ok
      refine ⟨_,rfl,h.two hx hy,rfl,?_⟩
      change (Fixed.word d.y j * Fixed.word d.x i) % 2^64 = _
      rw [term_eq,Nat.mod_eq_of_lt (term_lt _ _ _ _),Nat.mul_comm]
    · contradiction
  · split at ok
    next j i hx hf =>
      cases ok
      refine ⟨_,rfl,h.imm hx _,rfl,?_⟩
      rw [term_eq,← factor_eq d hf,Nat.mul_comm]
      exact wide (Fixed.word_lt _ _) (Fixed.word_lt _ _)
    · contradiction
  · split at ok
    next i j hq =>
      cases ok
      exact ⟨_,rfl,h.reg hq,rfl,Cutoff.cvt_apply _⟩
    next i j hq =>
      cases ok
      exact ⟨_,rfl,h.reg hq,rfl,(Cutoff.cvt_apply _).trans (Nat.mod_mod _ _)⟩
    · contradiction
  · contradiction

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
