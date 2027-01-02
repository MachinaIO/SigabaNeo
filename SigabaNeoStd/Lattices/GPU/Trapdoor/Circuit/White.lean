import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.WhiteRow
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.White

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store PtxSym Compiled Compiled.White
variable {C : Context} {r : C.Input} {p : Plan} {u : Buffers}
  {zs : ℕ → Row C} {t : WordTape}

def word (zs : ℕ → Row C) (i : ℕ) :=
  ofWord (block 64 (items (zs (i/128))) (i%128))

theorem word_eq (hz : ∀ k < p.s.warps, (zs k).bits r = result (p.row t k))
    (i : ℕ) (hi : i < p.s.coords) : (word zs i).read r = p.word t i := by
  have h := hz (i/128) ((p.active _).mp (by omega))
  have a := (Word.split_bits (m:=1) (n:=64*128) h).2
  rw [word,read_ofWord,items,block_eq a _ (Nat.mod_lt _ (by decide)),BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (p.word_lt t i)

def report (zs : ℕ → Row C) (k : ℕ) := ofWord (status (zs k))

theorem report_eq (hz : ∀ k < p.s.warps, (zs k).bits r = result (p.row t k))
    (k : ℕ) (hk : k < p.s.warps) : (report zs k).read r = p.rowReport t k := by
  have st := (Word.split_bits (m:=1) (n:=64*128) (hz k hk)).1
  have lt : (p.row t k).status < 2^1 := (Round.run_status ..).trans_lt (by decide)
  rw [report,read_ofWord,status,st,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl

def write (p : Plan) (u : Buffers) (y : Ram C) (zs : ℕ → Row C) (seed : NatWire C) :=
  let dst := y.paint 3 0 8 (fun i ↦ decide (i < p.s.coords)) (word zs)
  Ram.storeWord u (freeze u dst) 3 p.s.drawStatus 4 (worst seed (report zs) p.s.warps)

theorem write_eq {y : Ram C} {seed : NatWire C} {b : Bank}
    (hz : ∀ k < p.s.warps, (zs k).bits r = result (p.row t k))
    (hy : ∀ k j, k < 9 ∧ j < u.size k → y.read r k j = b k j)
    (hs : seed.read r = b.word 3 p.s.drawStatus 4) :
    view u ((write p u y zs seed).bits r) =
      u.save (p.image t (b.word 3 p.s.drawStatus 4) b.memory) := by
  have st := worst_congr seed (report zs) p.s.warps r _ _ hs (report_eq hz)
  have data := Ram.paint_eq (Ram.memory y r) 3 0 8 (fun i ↦ decide (i < p.s.coords)) (word zs)
  rw [write,Ram.storeWord_eq rfl,save_eq _ _ _ (Ram.put_eq data _ _ _ _),st]
  funext k j
  simp only [Buffers.save,Plan.image,Plan.flag,Block.Word.put,Block.Word.paint,
    decide_eq_true_eq]
  split
  · rename_i valid
    split
    · rfl
    split
    · rename_i written
      rw [word_eq hz _ written.2.2]
    · exact (congrFun (congrFun (observe_memory (y.read r)) k) j).trans
        ((hy k j valid).trans (congrFun (congrFun (observe_memory b) k) j).symm)
  · rfl

/-- Read all lane inputs from the supplied bank before the first launch
saves its nine resident buffers. -/
def noise (p : Plan) (u : Buffers) (x : Ram C) :=
  let seed := x.raw 3 p.s.drawStatus 4
  let lanes := Word.collectBlocks (row p (Tape.bank x)) p.s.warps
  (freeze u x).share (seed.cat lanes) fun y z ↦
    write p u (wires u y) (block (1+64*128) (Word.lower 32 _ z)) (ofWord (Word.upper 32 _ z))

theorem noise_eq (p : Plan) (u : Buffers) (x : Ram C) (r : C.Input) (h : p.s.Valid) :
    view u ((noise p u x).bits r) = u.save (p.image ((x.read r).tape 0)
      ((x.read r).word 3 p.s.drawStatus 4) (x.read r).memory) := by
  let t := Tape.bank x
  have ht := collect_eq (n:=p.s.warps) (row p t) r (fun k ↦ result (p.row (t.read r) k))
    (fun k hk ↦ row_eq p t k r h hk)
  unfold t at ht
  rw [Tape.read_bank] at ht
  unfold noise
  apply shared _ _ _ _ (fun z ↦ view u z = _)
  intro D s y z hy hz
  rw [Word.bits_cat,ht] at hz
  obtain ⟨l,m⟩ := Word.split_bits hz
  apply write_eq
  · exact fun _ hk ↦ block_eq m _ hk
  · intro k j valid
    rw [read_wires,hy,view_freeze,ite_eq_left valid]
  · rw [read_ofWord,l,Ram.raw_eq]

def proposal (s : Shape) (u : Buffers) (x : Ram C) := noise (Sample.whitePlan s u) u x

theorem proposal_eq (s : Shape) (u : Buffers) (x : Ram C) (r : C.Input) (h : s.Valid) :
    view u ((proposal s u x).bits r) = Sample.white s u (x.read r) :=
  noise_eq (Sample.whitePlan s u) u x r h

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
