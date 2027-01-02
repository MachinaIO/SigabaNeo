import SigabaNeoStd.Lattices.GPU.Runtime.SampleTape

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3700000

/-! Little-endian bit consumption. A partial last word stays in the
cursor. All reads are checked against this draw's own word budget. -/

structure Cursor where
  used : ℕ
  avail : ℕ
  buffer : ℕ

namespace Cursor
local notation "B" => (2^64 : ℕ)
def empty : Cursor := ⟨0,0,0⟩
def left (c : Cursor) (words : ℕ) := words - c.used
def remaining (c : Cursor) (words : ℕ) := 64*c.left words + c.avail
structure Valid (c : Cursor) (words : ℕ) : Prop where
  used : c.used ≤ words
  avail : c.avail < 64
  small : c.buffer < 2^c.avail

def source (c : Cursor) (xs : ℕ → ℕ) (n : ℕ) :=
  if c.avail < n then 2^c.avail*xs c.used+c.buffer else c.buffer
def take (c : Cursor) (xs : ℕ → ℕ) (n : ℕ) := c.source xs n % 2^n
def after (c : Cursor) (xs : ℕ → ℕ) (n : ℕ) : Cursor :=
  if c.avail < n then
    ⟨c.used+1,64-(n-c.avail),xs c.used/2^(n-c.avail)⟩
  else ⟨c.used,c.avail-n,c.buffer/2^n⟩

variable {words n i : ℕ} {c : Cursor} {xs : ℕ → ℕ}

theorem start (words : ℕ) : empty.Valid words := by
  constructor <;> simp [empty]

theorem Valid.buffer (h : c.Valid words) : c.buffer < B :=
  h.small.trans_le (Nat.pow_le_pow_right (by decide) h.avail.le)

theorem Valid.more (_h : c.Valid words) (b : n ≤ c.remaining words) (a : c.avail < n) :
    c.used < words := by unfold remaining left at b;omega

theorem lower (n : ℕ) (h : n ≤ 64) : 2^n ≤ B := Nat.pow_le_pow_right (by decide) h
theorem take_lt (c : Cursor) (xs : ℕ → ℕ) (h : n ≤ 64) : c.take xs n < B :=
  (Nat.mod_lt _ (by positivity : 0 < 2^n)).trans_le (lower n h)

theorem div_lt {x k : ℕ} (b : x < 2^k) (a : n ≤ k) : x/2^n < 2^(k-n) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel a]
  exact b

theorem next (h : c.Valid words) (bound : ∀ i, xs i < B) (hn : n ≤ 64)
    (b : n ≤ c.remaining words) :
    (c.after xs n).Valid words ∧ (c.after xs n).remaining words = c.remaining words-n := by
  rw [after];split
  · rename_i a
    have m := h.more b a
    exact ⟨⟨m,by dsimp;omega,div_lt (bound c.used) (by omega : n-c.avail ≤ 64)⟩,
      by simp only [remaining,left];omega⟩
  · rename_i a
    have u := h.avail
    exact ⟨⟨h.used,by dsimp;omega,div_lt h.small (by omega : n ≤ c.avail)⟩,
      by simp only [remaining,left];omega⟩

theorem ptrNext (param i words j : ℕ) :
    DoubleWord.plus (atWord param i words j) 8 = atWord param i words (j+1) := by
  simp only [atWord,DoubleWord.plus_eq,Regs.scaled_eq (by decide : 3 ≤ 64),DoubleWord.base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem access {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
    {C : List PInstr} {t : p.Id} {R : Loc → Prop} {M : Mem}
    (d : Device p P L C) (r : Accesses P.init M R)
    {x : ℕ → ℕ} (e : p.tape = tape p.work words x)
    (hi : i < p.work) (h : c.Valid words) (b : n ≤ c.remaining words) (a : c.avail < n) :
    Load (P.env t) R M (.sp .global) 8
      (Regs.offset (atWord L.coinsAddr i words c.used) 0) (coin x words i c.used) :=
  readCoin d t r e hi (h.more b a)

end Cursor
end SigabaNeo.Lattices.GPU.Runtime.Sample
