import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Gates

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {p : Param m} {r : C.Input} {i j c : ℕ}


namespace Gates

abbrev TileWord (C : Context) := Word C (64*2048)
abbrev Tiles (C : Context) (n : ℕ) := Word C ((64*2048)*n)

variable {t : Tables C}

def next (t : Tables C) (j : ℕ) (inv : Bool) (c : ℕ) (b : Pass) (v : Wires C) (i : ℕ) :=
  let a := pair net (t.roots inv j) inv c b v (b.pair i)
  if b.side i = 0 then a.1 else a.2

theorem value_next (ht : t.Agrees p r) (j : ℕ) (inv : Bool) (c : ℕ) (b : Pass)
    {v : Wires C} {f : Values} (hv : ∀ i < 2048, (v i).value r = f i) (hi : i < 2048) :
    (next t j inv c b v i).value r = Switching.stage (p.tab inv j) inv c b f i := by
  let k := b.pair i
  have eq := butterfly_value ht j inv (b.root c k) (v (b.place k 0)) (v (b.place k 1))
  rw [hv _ (b.place_lt (b.pair_lt hi) (by decide)),hv _ (b.place_lt (b.pair_lt hi) (by decide))]
    at eq
  unfold next Switching.stage
  split
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

def step (t : Tables C) (j : ℕ) (inv : Bool) (c : ℕ) (b : Pass) (v : TileWord C) : TileWord C :=
  t.keep v fun w a => Word.collect (next w j inv c b a.atWord) 2048

def transform (t : Tables C) (j : ℕ) (inv : Bool) (c : ℕ) :
    List Pass → TileWord C → TileWord C
  | [], v => v
  | b :: bs, v => transform t j inv c bs (step t j inv c b v)

theorem step_bits (ht : t.Agrees p r) (j : ℕ) (inv : Bool) (c : ℕ) (b : Pass)
    {f : Values} {v : TileWord C} (hv : packWords 2048 f = v.bits r) :
    packWords 2048 (Switching.stage (p.tab inv j) inv c b f) = (step t j inv c b v).bits r := by
  unfold step
  apply Tables.keep_bits (pred := fun w => packWords 2048 (Switching.stage (p.tab inv j) inv c b f) = w) ht
  intro D w a z hw ha
  refine packWords_eq_collect (fun i hi => (value_next hw j inv c b ?_ hi).symm)
  intro k hk
  rw [Word.value_atWord,← ha,← hv,read_packWords _ _ hk]

theorem transform_bits (ht : t.Agrees p r) (j : ℕ) (inv : Bool) (c : ℕ) (bs : List Pass)
    {f : Values} {v : TileWord C} (hv : packWords 2048 f = v.bits r) :
    packWords 2048 (stages (p.tab inv j) inv c bs f) = (transform t j inv c bs v).bits r := by
  induction bs generalizing f v with
  | nil => exact hv
  | cons b bs ih => exact ih (step_bits ht j inv c b hv)

variable {n : ℕ}

def read (a : Tiles C n) (c i : ℕ) :=
  (a.slice (64*2048*c) (64*2048)).atWord i

def lookup (a : Tiles C n) (b : Tile) (i : ℕ) := read a (b.owner i) (b.index i)

def Packed (n : ℕ) (v : ℕ → Values) (enabled : ℕ → Prop) (data : BitVec ((64*2048)*n)) :=
  ∀ c < n, enabled c → packWords 2048 (v c) = Unsigned.blockAt (64*2048) data c

theorem packed {v : ℕ → Values} {enabled : ℕ → Prop} {f : ℕ → TileWord C}
    (eq : ∀ c < n, enabled c → packWords 2048 (v c) = (f c).bits r) :
    Packed n v enabled ((Word.collectBlocks f n).bits r) := by
  intro c hc on
  rw [Word.blockAt_collect _ _ _ hc]
  exact eq _ hc on

theorem Packed.lookup_value {a : Tiles C n} {v : ℕ → Values} {enabled : ℕ → Prop}
    (h : Packed n v enabled (a.bits r)) (b : Tile) (k : ℕ)
    (hc : b.owner k < n) (on : enabled (b.owner k)) :
    (lookup a b k).value r = v (b.owner k) (b.index k) := by
  rw [lookup,read,Word.value_atWord,Word.bits_slice]
  change Unsigned.wordAt (Unsigned.blockAt (64*2048) (a.bits r) (b.owner k)) _ = _
  rw [← h _ hc on,read_packWords _ _ (b.index_lt k)]

end Gates

end SigabaNeo.Lattices.GPU.Switching
