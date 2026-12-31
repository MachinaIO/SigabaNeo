import SigabaNeoStd.GPU.PTX.Block.Independent
import SigabaNeoStd.GPU.PTX.Block.Trace

/-!
# All interleavings of independent MP12 lanes

A lane can overwrite its own words after reading them. The static read set
contains only immutable bytes. The partition proof checks ownership even
for in-place kernels and the frame covers addresses omitted by the grid.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {C : List PInstr} {M : Mem}
  {R : WriteSet} {W : T → WriteSet}

/-- One completed lane with a private output set. -/
def Done (P : Machine T) (t : T) (R : WriteSet) (W : T → WriteSet) (M : Mem) :=
  ∃ z, Lane P t (fun l => R l ∨ W t l) P.init M (P.env t).start z (W t) ∧
    z.pc = (P.env t).code.length ∧ z.fault = false

theorem done {F : WriteSet} {a : Thread} {pc : ℕ} {ρ : SymRegs}
    (h : Lane P t F P.init M (P.env t).start a (W t)) (ha : Abs a pc ρ)
    (hc : (P.env t).code = C) (he : C[pc]? = some (none,.exit))
    (hr : ∀ l, F l → R l ∨ W t l) : Done P t R W M := by
  have last : (P.env t).code[a.pc]? = some (none,.exit) := by rw [hc,ha.2.1,he]
  have z := h.follow (Lane.exit (R := blank) ha.1 last)
    (fun _ e => e.elim) (fun _ _ e => e.elim)
  simp only [blank,or_false] at z
  exact ⟨_,Spec.inputs z hr,rfl,ha.1⟩

def Result (P : Machine T) (s : State T) :=
  Ended P s ∧ Spec P (fun _ => True) 2 (fun _ => True) (fun _ => True) (initial P) s

structure Output (P : Machine T) (W : T → WriteSet) (M : Mem) (z : State T) : Prop where
  finished : Result P z
  changed : ∀ l, (∃ t, W t l) → z.mem l = M l
  preserved : ∀ l, (¬∃ t, W t l) → z.mem l = P.init l

/-- The final memory is specified on every location, including bytes
outside the output set. This uses the repository's PTX scheduling rule. -/
def Completed (P : Machine T) (W : T → WriteSet) (M : Mem) : Prop :=
  ∃ z, Output P W M z

theorem complete [Fintype T] (hc : ∀ t, (P.env t).code = C)
    (hi : independent C) (free : ∀ t l, W t l → ¬R l)
    (unique : ∀ i j l, W i l → W j l → i = j) (run : ∀ t, Done P t R W M) :
    Completed P W M := by
  classical
  unfold Done at run
  choose stop go halt using run
  let U (l : Loc) := ∃ t, W t l
  let z : State T := ⟨stop,fun l => if U l then M l else P.init l⟩
  have hw (l : Loc) (h : U l) : z.mem l = M l := ite_eq_left h
  have keep (l : Loc) (h : ¬U l) : z.mem l = P.init l := ite_eq_right h
  have cut : Partition (fun _ => True) (fun _ => True) U
      (fun i t => t = i) (fun i l => R l ∨ W i l) W :=
    ⟨by simp,fun _ _ _ a b => a.symm.trans b,fun _ _ _ => trivial,fun _ => Iff.rfl,
      fun i j l h g => unique i j l h (g.elim (fun a => a.resolve_left (free _ _ h)) id)⟩
  have spec : Spec P (fun _ => True) 0 (fun _ => True) U (initial P) z :=
    Spec.parallel cut (fun t => (go t).toSpec rfl rfl (fun _ _ => rfl)
      (fun _ h => hw _ ⟨_,h⟩)) (fun t _ => .inl (halt t).1)
  refine ⟨z,⟨halt,?_⟩,hw,keep⟩
  have h := (spec.independent hc hi).frame (U := fun _ => True) (fun l _ => keep l)
  simpa only [or_true] using h

def shape (n x y z : ℕ) (args : List ℕ) (heap : List Alloc) : KLaunch :=
  {grid := (x,y,z), block := (n,1,1), dyn := 0, args := args, allocs := heap}

abbrev grid (x y : ℕ) := shape 256 x y 1
abbrev Lanes (n x y z : ℕ) := Fin (x*y*z) × Fin (n*1*1)
abbrev Threads (x y : ℕ) := Lanes 256 x y 1

variable {x y : ℕ} {args : List ℕ} {heap : List Alloc}

def index (t : Threads x y) := t.1.val% x * 256 + t.2.val
def row (t : Threads x y) := t.1.val / x

theorem index_bound (hx : 0 < x) (t : Threads x y) : index t < x*256 := by
  have := Nat.mod_lt t.1.val hx
  unfold index
  omega

theorem row_bound (hx : 0 < x) (t : Threads x y) : row t < y := by
  rw [row,Nat.div_lt_iff_lt_mul hx]
  exact (Nat.lt_of_lt_of_eq t.1.isLt ((Nat.mul_one _).trans (Nat.mul_comm x y)))

theorem lane_unique {s t : Threads x y} (h : index s = index t) (hr : row s = row t) :
    s = t := by
  have hs := Nat.mod_add_div s.1.val x
  have ht := Nat.mod_add_div t.1.val x
  unfold index at h
  unfold row at hr
  rw [hr] at hs
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem window {n z : ℕ} (d : KDecoded) (t : Lanes n x y z) :
    (((shape n x y z args heap).prog d).env t).window = 0 := by
  change (shape n x y z args heap).clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
  rw [rank_zero _ rfl,Nat.zero_mul]

def axes (rev two : Bool) : List Lachesis.PTX.SReg :=
  (if rev then [.ntid .x,.ctaid .x] else [.ctaid .x,.ntid .x]) ++
    .tid .x :: (if two then [.ctaid .y] else [])

def entry (t : Threads x y) (rev two : Bool) : SymRegs :=
  (if rev then [(0,256),(1,u (t.1.val % x))] else [(0,u (t.1.val % x)),(1,256)]) ++
    (2,u t.2.val) :: (if two then [(3,u (row t))] else [])

theorem mad (t : Threads x y) (h : index t < 2^32) :
    low32 (u (t.1.val%x) * 256 + u t.2.val) = u (index t) := by
  unfold index at *
  change low32 (u _ * u 256 + u _) = _
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, low32_ofNat h]

theorem stride {i w : ℕ} (hi : i < 2^32) (hw : w < 2^32) :
    wide (u i) (u w) = u (w*i) := by
  rw [wide,toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hw,Nat.mul_comm]

theorem start {d : KDecoded} {rev two : Bool} (t : Threads x y) (hx : x < 2^31)
    (hy : y ≤ 65535) (hd : d.sregs = axes rev two) :
    Abs (((grid x y args heap).prog d).env t).start 0 (entry t rev two) := by
  rcases d with ⟨body,regs,vars,e,dirs,p,q,g⟩
  change regs = _ at hd
  subst regs
  have hp : 0 < x := by
    have h : 0 < x*y*1 := Nat.zero_lt_of_lt t.1.isLt
    by_contra! a
    rw [show x = 0 by omega,Nat.zero_mul,Nat.zero_mul] at h
    omega
  have hy' := row_bound hp t
  have hx' := Nat.mod_lt t.1.val hp
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 | 1 =>
    all_goals cases rev
    all_goals first
    | (have e : (256 : UInt64) = v := Option.some.inj h; rw [← e]; rfl)
    | (have e : u (t.1.val%x) = v := Option.some.inj h
       rw [← e,toNat_ofNat_lt (by omega)]
       rfl)
  | 2 =>
    cases rev <;> (have e : u t.2.val = v := Option.some.inj h
                   rw [← e,toNat_ofNat_lt (by omega)]
                   conv_rhs => rw [← Nat.mod_eq_of_lt t.2.isLt]
                   rfl)
  | 3 =>
    cases two
    · cases rev <;> cases h
    cases rev <;> (have e : u (row t) = v := Option.some.inj h
                   rw [← e,toNat_ofNat_lt (by omega)]
                   conv_rhs => rw [← Nat.mod_eq_of_lt hy']
                   rfl)
  | _+4 => cases rev <;> cases two <;> cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
