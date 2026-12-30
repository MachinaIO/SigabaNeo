import SigabaNeoStd.Lattices.GPU.Run.Switching.Values

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! A 256-thread block owns 2048 coefficients. Local stages use a
contiguous tile. Outer stages use 32 columns of a 64-by-128 matrix,
padding each row of the shared array by one word. -/

inductive Tile where
  | line | column
  deriving DecidableEq

namespace Tile

def slot : Tile → ℕ → ℕ
  | .line, i => i
  | .column, i => 33*(i/32) + i%32

def unpad : Tile → ℕ → ℕ
  | .line, i => i
  | .column, i => 32*(i/33) + i%33

def pos : Tile → ℕ → ℕ → ℕ
  | .line, c, i => 2048*(c%4) + i
  | .column, c, i => 128*(i/32) + 32*(c%4) + i%32

def word (a : Tile) (c i : ℕ) := 8192*(c/4) + a.pos c i

def index : Tile → ℕ → ℕ
  | .line, k => k%2048
  | .column, k => 32*(k%8192/128) + k%32

def owner : Tile → ℕ → ℕ
  | .line, k => k/2048
  | .column, k => 4*(k/8192) + k/32%4

variable (a : Tile) {i j c d k n : ℕ}

theorem slot_lt (hi : i < 2048) : a.slot i < 2112 := by
  cases a <;> simp [slot] <;> omega

@[simp] theorem unpad_slot (i : ℕ) : a.unpad (a.slot i) = i := by
  cases a <;> simp [unpad,slot]; omega

theorem injective : Function.Injective a.slot :=
  Function.LeftInverse.injective (a.unpad_slot)

theorem pos_lt (c : ℕ) (hi : i < 2048) : a.pos c i < 8192 := by
  cases a <;> simp [pos] <;> omega

theorem word_lt (hc : c < 4*n) (hi : i < 2048) : a.word c i < 8192*n := by
  have := a.pos_lt c hi
  unfold word
  omega

theorem owner_lt (hk : k < 8192*n) : a.owner k < 4*n := by
  cases a <;> simp [owner] <;> omega

theorem index_lt (k : ℕ) : a.index k < 2048 := by
  cases a <;> simp [index] <;> omega

theorem cover (k : ℕ) : a.word (a.owner k) (a.index k) = k := by
  cases a <;> simp [word,owner,index,pos] <;> omega

theorem owner_word (c : ℕ) (hi : i < 2048) : a.owner (a.word c i) = c := by
  cases a <;> simp [word,owner,pos] <;> omega

theorem index_word (c : ℕ) (hi : i < 2048) : a.index (a.word c i) = i := by
  cases a <;> simp [word,index,pos] <;> omega

theorem unique (hi : i < 2048) (hj : j < 2048) (h : a.word c i = a.word d j) :
    c = d ∧ i = j := by
  have co := congrArg a.owner h
  have ix := congrArg a.index h
  rw [a.owner_word _ hi,a.owner_word _ hj] at co
  rw [a.index_word _ hi,a.index_word _ hj] at ix
  exact ⟨co,ix⟩

theorem line_word (c i : ℕ) : Tile.line.word c i = c*2048+i := by
  simp [word,pos];omega

theorem column_shift (d c i : ℕ) :
    Tile.column.word (4*d+c%4) i = 8192*d + Tile.column.pos c i := by
  simp [word,pos];omega

end Tile

/-- Level numbers follow the CUDA loop. The six outer levels insert
the missing bit in the row number while retaining five column bits. -/
inductive Pass where
  | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13
  deriving DecidableEq

namespace Pass

def tile : Pass → Tile
  | .s1 | .s2 | .s3 | .s4 | .s5 | .s6 | .s7 => .line
  | _ => .column

def half : Pass → ℕ
  | .s1 => 1
  | .s2 => 2
  | .s3 => 4
  | .s4 => 8
  | .s5 => 16
  | .s6 => 32
  | .s7 => 64
  | .s8 => 32
  | .s9 => 64
  | .s10 => 128
  | .s11 => 256
  | .s12 => 512
  | .s13 => 1024

def shift : Pass → ℕ
  | .s1 => 12
  | .s2 => 11
  | .s3 => 10
  | .s4 => 9
  | .s5 => 8
  | .s6 => 7
  | .s7 => 6
  | .s8 => 5
  | .s9 => 4
  | .s10 => 3
  | .s11 => 2
  | .s12 => 1
  | .s13 => 0

def place (b : Pass) (j k : ℕ) := 2*b.half*(j/b.half) + j%b.half + b.half*k
def pair (b : Pass) (i : ℕ) := b.half*(i/(2*b.half)) + i%b.half
def side (b : Pass) (i : ℕ) := i / b.half % 2

def root (b : Pass) (c j : ℕ) :=
  let lo := j%b.half
  (match b.tile with
   | .line => lo
   | .column => Tile.column.pos c lo) * 2^b.shift

variable (b : Pass) {i j k : ℕ}

theorem root_lt (c j : ℕ) : b.root c j < 4096 := by
  cases b <;> simp [root,half,tile,Tile.pos,shift] <;> omega

theorem place_lt (hj : j < 1024) (hk : k < 2) : b.place j k < 2048 := by
  cases b <;> simp [place,half] <;> omega

theorem pair_lt (hi : i < 2048) : b.pair i < 1024 := by
  cases b <;> simp [pair,half] <;> omega

theorem side_lt (i : ℕ) : b.side i < 2 := Nat.mod_lt _ (by decide)

theorem cover (i : ℕ) : b.place (b.pair i) (b.side i) = i := by
  cases b <;> simp [pair,side,place,half] <;> omega

theorem pair_place (j : ℕ) (hk : k < 2) : b.pair (b.place j k) = j := by
  cases b <;> simp [pair,place,half] <;> omega

theorem side_place (j : ℕ) (hk : k < 2) : b.side (b.place j k) = k := by
  cases b <;> simp [side,place,half] <;> omega

end Pass

end SigabaNeo.Lattices.GPU.Switching
