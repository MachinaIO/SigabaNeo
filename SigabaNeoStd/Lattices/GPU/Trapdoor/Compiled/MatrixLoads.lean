import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainderSteps

/-!
# Instructions 97 to 162 of raw_matrix_mul_kernel: the two operand loads

Each term of the inner product reads one word of the left matrix and one word of
the right matrix. Both reads follow the same compiled shape: a flat index is split
into a quotient and a remainder by a 32-bit division, the limb view is read from the
parameter block, the cell address is formed with wrapping 64-bit arithmetic and the
word is loaded through a generic pointer.

| lines | instructions |
| --- | --- |
| 97..112 | row and inner index of the left operand |
| 113..129 | left view and the load into register 118 |
| 130..145 | inner and column index of the right operand |
| 146..162 | right view and the load into register 144 |

The host never sets `transpose_rhs`, so register 66 holds one.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {pc : ℕ} {ρ A B σ : SymRegs}

/-- One limb view of a matrix as the kernel receives it. -/
structure Parameters where
  address : UInt64
  rowStep : UInt64
  colStep : UInt64
  stride : UInt64

/-- The address of word `k` of the cell in row `r` and column `c`. The arithmetic
wraps as in the kernel, which lets a conjugate view carry a negative stride. -/
def Parameters.atCell (v : Parameters) (r c k : ℕ) : ℕ :=
  (v.rowStep * u r + v.address + v.colStep * u c + v.stride * u k).toNat

/-- The parameter block at `base` holds the view `v` of 4-byte words. -/
def Reads (env : Env Reg Loc) (R : WriteSet) (M : Mem) (base : ℕ) (v : Parameters) : Prop :=
  Load env R M (.sp .param) 8 (base+8) v.rowStep.toNat ∧
  Load env R M (.sp .param) 8 base v.address.toNat ∧
  Load env R M (.sp .param) 8 (base+16) v.colStep.toNat ∧
  Load env R M (.sp .param) 8 (base+24) v.stride.toNat ∧
  Load env R M (.sp .param) 4 (base+32) 4

/-! ## Generic rules -/

/-- Registers that the frame already holds may be listed in front of it. -/
theorem expose (held : Live ρ A) (h : Abs s pc ρ) : Abs s pc (A ++ ρ) :=
  h.sub fun r v hv => by
    rw [Roots.look_append] at hv
    cases hl : look A r with
    | none =>
      rw [hl] at hv
      exact hv
    | some y =>
      rw [hl] at hv
      cases hv
      exact held.sub r _ hl

/-- Narrow a register list under a frame of registers below `n`. Every register the
longer list holds is either a temporary from `n` upwards or kept by the shorter list. -/
theorem trim {n : ℕ} (live : Live σ B)
    (ok : σ.all (fun x => decide (n ≤ x.1) || (look B x.1).isSome) = true)
    (keep : ∀ r ∈ ρ, r.1 < n) :
    ∀ r v, look (B ++ ρ) r = some v → look (σ ++ ρ) r = some v := by
  intro r v hv
  rw [Roots.look_append] at hv ⊢
  cases ho : look B r with
  | some x =>
    rw [ho] at hv
    cases hv
    rw [live.sub _ _ ho]
    rfl
  | none =>
    rw [ho] at hv
    have hv' : look ρ r = some v := hv
    cases hw : look σ r with
    | none => exact hv
    | some y =>
      have e : (decide (n ≤ r) || (look B r).isSome) = true :=
        List.all_eq_true.mp ok _ (Roots.look_mem hw)
      have lt : r < n := keep _ (Roots.look_mem hv')
      rw [ho] at e
      simp only [Option.isSome_none, Bool.or_false, decide_eq_true_eq] at e
      omega

/-- One scalar load through a 64-bit register with a displacement, followed by `n`
lines of accepted arithmetic, under any further registers `ρ`. -/
theorem ldThen {sp : Win} {w d r k : ℕ} {x v : UInt64}
    (h : Abs s pc (A ++ ρ)) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hl : Load (P.env t) R M sp w (off x k).toNat v.toNat)
    (hi : C[pc]? = some (none,.ld .weak sp w [d] (.disp r 64 (Int.ofNat k))))
    (hr : look A r = some x)
    (n : ℕ) (σ : SymRegs) (len : ((C.drop (pc+1)).take n).length = n)
    (he : Roots.exec ((C.drop (pc+1)).take n) ((d,v)::A) = some σ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1+n) (σ ++ ρ) := by
  have hx : src (A ++ ρ) (.disp r 64 (Int.ofNat k)) = some (off x k) := by
    change (look (A ++ ρ) r).map (fun y => off y k) = _
    rw [Roots.look_append, hr]
    rfl
  have now : (P.env t).code[s.pc]? =
      some (none,.ld .weak sp w [d] (.disp r 64 (Int.ofNat k))) := by
    rw [hc,h.2.1,hi]
  have ha : Abs (s.set d v.toNat).adv (pc+1) (((d,v)::A) ++ ρ) := h.set d v
  obtain ⟨z,lz,hz⟩ := steps (R := R) (M := M) (N := N) ha hc hw n σ len he
  exact ⟨z,(Lane.load h.1 now (src_ok h hw hx) hl).before lz,hz⟩

/-! ## One operand -/

/-- The first line of an operand read. -/
def start : Bool → ℕ
  | false => 97
  | true => 130

/-- The registers an operand read starts from. The flat index is `q*d+c`. The left
read finds its two summands in registers 58 and 63. The right read multiplies
registers 58 and 11 and adds register 35. -/
def ins (right : Bool) (q c d e base k : ℕ) : SymRegs :=
  match right with
  | false => [(58,u c),(63,u (q*d)),(10,u d),(64,u base),(23,u k)]
  | true =>
    [(58,u q),(11,u d),(35,u c),(65,u e),(66,1),(67,u d),(68,u base),(23,u k)]

/-- The flat index as the kernel computes it. -/
def dividend (right : Bool) (q c d : ℕ) : UInt64 :=
  match right with
  | false => u c + u (q*d)
  | true => u q * u d + u c

/-- The register that receives the loaded word. -/
def out : Bool → ℕ
  | false => 118
  | true => 144

/-- The first temporary of an operand read. -/
def first : Bool → ℕ
  | false => 93
  | true => 119

/-- Line counts before the width test, between its target and the division, and
after the division. -/
def before : Bool → ℕ
  | false => 4
  | true => 7

def middle : Bool → ℕ
  | false => 3
  | true => 2

def after : Bool → ℕ
  | false => 4
  | true => 3

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/- The lines of one operand read. The two sides differ only in the tables above. -/
set_option hygiene false in
local macro "read_operand" side:term : tactic => `(tactic| (
    obtain ⟨a₁,l₁,h₁⟩ := steps (R := R) (M := M) (N := N) h hc hw (before $side) _ rfl rfl
    obtain ⟨a₂,l₂,h₂⟩ := taken (R := R) (M := M) (N := N) h₁ hc
      (v := if (dividend $side q c d ||| u d) &&& u 18446744069414584320 = 0 then 1 else 0)
      rfl rfl flag
    obtain ⟨a₃,l₃,h₃⟩ := steps (R := R) (M := M) (N := N) h₂ hc hw (middle $side) _ rfl rfl
    obtain ⟨a₄,l₄,h₄⟩ := opStep (R := R) (M := M) (N := N) h₃ hc hw
      (o := .div 32 false) rfl [low32 (dividend $side q c d),low32 (u d)] rfl rfl
      (show (if (low32 (u d)).toNat % 2^32 = 0 then _ else none) = none from
        ite_eq_right (by rw [nonzero]; exact not_false)) (u q) quotient
    obtain ⟨a₅,l₅,h₅⟩ := steps (R := R) (M := M) (N := N) h₄ hc hw (after $side) _ rfl rfl
    obtain ⟨b₁,m₁,g₁⟩ := ldThen (N := N) h₅ hc hw r₁ rfl rfl 1 _ rfl rfl
    obtain ⟨b₂,m₂,g₂⟩ := ldThen (N := N) g₁ hc hw r₂ rfl rfl 1 _ rfl rfl
    obtain ⟨b₃,m₃,g₃⟩ := ldThen (N := N) g₂ hc hw r₃ rfl rfl 2 _ rfl rfl
    obtain ⟨b₄,m₄,g₄⟩ := ldThen (N := N) g₃ hc hw r₄ rfl rfl 2 _ rfl rfl
    obtain ⟨b₅,m₅,g₅⟩ := ldThen (N := N) g₄ hc hw (v := 4) r₅ rfl rfl 1 _ rfl rfl
    obtain ⟨b₆,m₆,g₆⟩ := taken (R := R) (M := M) (N := N) g₅ hc (v := 1) rfl rfl (by decide)
    obtain ⟨b₇,m₇,g₇⟩ := ldThen (N := N) g₆ hc hw word rfl rfl 0 _ rfl rfl
    obtain ⟨z,lz,hz⟩ := branch (R := R) (M := M) (N := N) g₇ hc (g := none) rfl rfl
    exact ⟨z,l₁.before <| l₂.before <| l₃.before <| l₄.before <| l₅.before <| m₁.before <|
      m₂.before <| m₃.before <| m₄.before <| m₅.before <| m₆.before <| m₇.before lz,
      hz.sub (trim (n := first $side)
        (B := (out $side,u a) :: ins $side q c d e base k) (by live) rfl keep)⟩))

/-- Lines 97 to 129 for the left operand and lines 130 to 162 for the right operand:
the word at row `q` and column `c` of the view at `base` arrives in the output
register. -/
theorem cell (right : Bool) (v : Parameters) {q c d e base k a : ℕ}
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (hcd : c < d) (hx : q*d+c < 2^32) (hd : d < 2^32) (ha : a < 2^32)
    (hb : base+32 < 2^64) (keep : ∀ x ∈ ρ, x.1 < first right)
    (reads : Reads (P.env t) R M base v)
    (load : Load (P.env t) R M .generic 4 (v.atCell q c k) a)
    (h : Abs s (start right) (ins right q c d e base k ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (start right + 33) ((out right,u a) :: (ins right q c d e base k ++ ρ)) := by
  have dpos : 0 < d := by omega
  have hq : q < 2^32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right q dpos) (by omega)
  have hd64 : d < 2^64 := hd.trans (by decide)
  have hx64 : q*d+c < 2^64 := hx.trans (by decide)
  have hD : dividend right q c d = u (q*d+c) := by
    cases right
    · show u c + u (q*d) = _
      rw [add_comm, ← UInt64.ofNat_add]
    · show u q * u d + u c = _
      rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
  have flag : (if (dividend right q c d ||| u d) &&& u 18446744069414584320 = 0
      then (1 : UInt64) else 0) ≠ 0 := by
    rw [hD, ite_eq_left ((wide_flag hx64 hd).mpr hx)]
    decide
  have nonzero : ((low32 (u d)).toNat % 2^32 = 0) = False := by
    rw [low32_ofNat hd, toNat_ofNat_lt hd64, Nat.mod_eq_of_lt hd]
    exact eq_false (by omega)
  have quotient : (low32 (dividend right q c d)).toNat % 2^32 /
      ((low32 (u d)).toNat % 2^32) = (u q).toNat := by
    rw [hD, low32_ofNat hx, low32_ofNat hd, toNat_ofNat_lt hx64, toNat_ofNat_lt hd64,
      toNat_ofNat_lt (hq.trans (by decide)), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hd,
      Nat.mul_comm, Nat.mul_add_div dpos, Nat.div_eq_of_lt hcd, Nat.add_zero]
  have remainder : dividend right q c d - low32 (u q) * u d = u c := by
    rw [hD, low32_ofNat hq, ← UInt64.ofNat_mul,
      show u (q*d+c) = u (q*d) + u c from UInt64.ofNat_add _ _]
    rw [UInt64.add_comm]
    exact UInt64.add_sub_cancel (u c) (u (q*d))
  have word : Load (P.env t) R M .generic 4
      (off (v.rowStep * low32 (u q) + v.address +
        v.colStep * (dividend right q c d - low32 (u q) * u d) + v.stride * u k) 0).toNat
      (u a).toNat := by
    rw [remainder, low32_ofNat hq, toNat_ofNat_lt (ha.trans (by decide))]
    exact load
  have at_ (j : ℕ) (hj : j ≤ 32) : (off (u base) j).toNat = base + j := by
    rw [off_eq, UInt64.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := reads
  rw [← at_ 8 (by decide)] at r₁
  have r₂ : Load (P.env t) R M (.sp .param) 8 (off (u base) 0).toNat v.address.toNat := by
    rw [at_ 0 (by decide)]
    exact r₂
  rw [← at_ 16 (by decide)] at r₃
  rw [← at_ 24 (by decide)] at r₄
  rw [← at_ 32 (by decide)] at r₅
  cases right
  · read_operand false
  · read_operand true

/-! ## Both operands -/

/-- The registers the inner product body holds on entry to line 97. -/
def held (inner cols k col i row limb : ℕ) : SymRegs :=
  [(10,u inner),(11,u cols),(23,u k),(35,u col),(58,u i),(63,u (row*inner)),
    (64,u (262144+48*limb)),(65,u (col*inner)),(66,1),(67,u cols),(68,u (524288+48*limb))]

/-- Lines 97 to 162: word `k` of the left cell `(row,i)` arrives in register 118 and
word `k` of the right cell `(i,col)` in register 144. -/
theorem operands (left right : Parameters) {inner cols k col i row limb a b : ℕ}
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, r.1 < 93) (hi : i < inner) (hcol : col < cols)
    (hrow : row*inner+i < 2^32) (hflat : i*cols+col < 2^32)
    (hinner : inner < 2^32) (hcols : cols < 2^32) (hlimb : limb < 2)
    (ha : a < 2^32) (hb : b < 2^32)
    (readLeft : Reads (P.env t) R M (262144+48*limb) left)
    (readRight : Reads (P.env t) R M (524288+48*limb) right)
    (loadLeft : Load (P.env t) R M .generic 4 (left.atCell row i k) a)
    (loadRight : Load (P.env t) R M .generic 4 (right.atCell i col k) b)
    (h : Abs s 97 (held inner cols k col i row limb ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 163 ([(118,u a),(144,u b)] ++ (held inner cols k col i row limb ++ ρ)) := by
  obtain ⟨y,ly,hy⟩ := cell (R := R) (M := M) (N := N) false left (e := 0) hc hw hi hrow
    hinner ha (by omega)
    (fun x hx => by
      rcases List.mem_append.mp hx with m|m
      · have ok : (held inner cols k col i row limb).all (fun x => decide (x.1 < 93)) = true :=
          rfl
        exact of_decide_eq_true (List.all_eq_true.mp ok _ m)
      · exact keep _ m)
    readLeft loadLeft (expose (by live) h)
  obtain ⟨z,lz,hz⟩ := cell (R := R) (M := M) (N := N) true right (e := col*inner) hc hw hcol
    hflat hcols hb (by omega)
    (fun x hx => by
      have ok : ((out false,u a) :: (ins false row i inner 0 (262144+48*limb) k ++
          held inner cols k col i row limb)).all (fun x => decide (x.1 < 119)) = true := rfl
      have split : x ∈ ((out false,u a) :: (ins false row i inner 0 (262144+48*limb) k ++
          held inner cols k col i row limb)) ∨ x ∈ ρ := by
        simpa [ins, List.mem_append, or_assoc] using hx
      rcases split with m|m
      · exact of_decide_eq_true (List.all_eq_true.mp ok _ m)
      · exact (keep _ m).trans (by decide))
    readRight loadRight (expose (by live) hy)
  refine ⟨z,ly.before lz,hz.sub ?_⟩
  exact trim
    (σ := (out true,u b) :: (ins true i col cols (col*inner) (524288+48*limb) k ++
      (out false,u a) :: (ins false row i inner 0 (262144+48*limb) k ++
        held inner cols k col i row limb)))
    (B := [(118,u a),(144,u b)] ++ held inner cols k col i row limb) (n := 93)
    (by live) rfl keep

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
