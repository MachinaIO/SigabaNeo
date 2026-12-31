import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarDepot

/-!
# The coin comparison after a cutoff call

`compare` in `cuda/gaussian.cuh` accepts a proposal when its 192-bit coin is
strictly below the cutoff that the device call returned. The compiled code
stores the six cutoff words and the six coin words in the local frame of the
thread and then scans both arrays from the most significant word.

This file joins the stores of `ScalarCoin.lean` with the scan of
`WordOrder.lean` through the frame of `ScalarDepot.lean`. The scan reads
exactly the bytes that the stores wrote, so the result does not depend on the
initial contents of the frame. One theorem covers every site that carries the
certificates of `Code`. It ends at the first instruction after the scan and
does not cover the packing of the result that follows.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Compare
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-! ## The result -/

/-- The accept bit of `compare`: one exactly when the coin is strictly below the cutoff. -/
def bit (coin cut : ℕ) : ℕ := if coin < cut then 1 else 0

theorem bit_one {coin cut : ℕ} : bit coin cut = 1 ↔ coin < cut := by
  unfold bit
  split <;> simp [*]

theorem bit_zero {coin cut : ℕ} : bit coin cut = 0 ↔ cut ≤ coin := by
  unfold bit
  split <;> omega

/-- A coin equal to the cutoff is rejected. -/
theorem bit_tie (cut : ℕ) : bit cut cut = 0 := bit_zero.mpr le_rfl

/-! ## Sites -/

/-- A compiled copy: the block that stores both arrays, the scan, the cutoff
call that precedes them and the local frame. -/
structure Site where
  coin : Coin.Site
  loop : Lex.Site
  call : Cutoff.Call
  frame : Depot.Frame

namespace Site

/-- The first PC after the comparison. -/
def stop (j : Site) : ℕ := j.loop.equal

/-- The register that holds the accept bit. -/
def flag (j : Site) : ℕ := j.loop.base+3

/-- The registers outside the eighteen that the two blocks write. -/
def Kept (j : Site) (r : ℕ) : Prop := r < j.coin.low+1742 ∨ j.coin.low+1759 < r

end Site

/-- The certificates of a site in a decoded kernel. The scan starts where the
stores end, reads the coin on the left and the cutoff on the right, and its
registers directly follow the temporaries of the stores. -/
structure Code (j : Site) (d : KDecoded) : Prop where
  coin : Coin.Code j.coin d.body
  after : Coin.After j.coin j.call
  order : Lex.Order j.loop d.body 1 0
  frame : j.frame.In d
  pc : j.coin.stop = j.loop.pc
  left : j.loop.left = j.coin.coin
  right : j.loop.right = j.coin.thr
  base : j.loop.base = j.coin.low+1749
  size : j.loop.size = 6

variable {lanes x y z : ℕ} {args : List ℕ} {heap : List Alloc} {d : KDecoded}
  {j : Site} {t : Lanes lanes x y z} {M N : Mem} {R : WriteSet} {o s : Thread}
  {g bucket p a b e : ℕ} {l : Loc}

/-- The bytes that a thread writes: the cutoff array and the coin array of its frame. -/
def wrote (f : Depot.Frame) (t : Lanes lanes x y z) : WriteSet :=
  fun l => Depot.region f t Depot.cutWord 6 l ∨ Depot.region f t Depot.coinWord 6 l

/-- The written bytes are the words 24 to 35 of the frame of the thread. -/
theorem wrote_iff {f : Depot.Frame} : wrote f t l ↔ Depot.region f t Depot.cutWord 12 l := by
  constructor
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨i,by omega,h⟩
    · refine ⟨6+i,by omega,?_⟩
      rwa [show Depot.cutWord+(6+i) = Depot.coinWord+i by unfold Depot.coinWord Depot.cutWord;omega]
  · rintro ⟨i,hi,h⟩
    by_cases lt : i < 6
    · exact .inl ⟨i,lt,h⟩
    · refine .inr ⟨i-6,by omega,?_⟩
      rwa [show Depot.coinWord+(i-6) = Depot.cutWord+i by unfold Depot.coinWord Depot.cutWord;omega]

/-- Only the thread itself owns a written byte. -/
theorem wrote.thread {f f' : Depot.Frame} {t' : Lanes lanes x y z}
    (h : wrote f t l) (h' : wrote f' t' l) : t = t' :=
  (wrote_iff.mp h).thread (wrote_iff.mp h')

/-- A written byte is thread-private local memory. -/
theorem wrote.private {f : Depot.Frame} (h : wrote f t l) : Depot.Private l :=
  (wrote_iff.mp h).private

/-- Functional correctness of the comparison at one site, from the return of
the cutoff call to the first instruction after the scan.

The assumptions on the state are the output of the cutoff call, the two array
addresses and the four tape registers. The prefix `p` is the 26-bit prefix of
the sample and `a`, `b` and `e` are the three tie words. The memory `N` is any
memory that holds both arrays in the frame of the thread. The read set only
has to contain the written bytes, and nothing is assumed about the initial
memory `M`.

The flag register holds one exactly when the coin is strictly below the
cutoff, so equality gives zero. The lane writes the twelve words of the two
arrays and no other byte, and every register outside the eighteen of the two
blocks keeps its value. -/
theorem run (code : Code j d) (ret : j.call.Output o g bucket s)
    (thr : s.regs j.coin.thr = some (j.frame.base+96))
    (coin : s.regs j.coin.coin = some (j.frame.base+120))
    (pre : s.regs j.coin.pre = some p) (ra : s.regs j.coin.a = some a)
    (rb : s.regs j.coin.b = some b) (rd : s.regs j.coin.d = some e)
    (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64) (he : e < 2^64)
    (cut : Depot.Holds j.frame t Depot.cutWord 6 (Fixed.cutoff g bucket) N)
    (toss : Depot.Holds j.frame t Depot.coinWord 6 (Coin.value p a b e) N)
    (hR : ∀ l, wrote j.frame t l → R l) :
    ∃ u, Lane ((shape lanes x y z args heap).prog d) t R M N s u (wrote j.frame t) ∧
      u.fault = false ∧ u.pc = j.stop ∧
      u.regs j.flag = some (bit (Coin.value p a b e) (Fixed.cutoff g bucket)) ∧
      ∀ r, j.Kept r → u.regs r = s.regs r := by
  have hc : (((shape lanes x y z args heap).prog d).env t).code = d.body := rfl
  have room := code.frame.room
  -- The stores of both arrays.
  obtain ⟨m,first,safe,line,keep⟩ := Coin.after (R := R) (M := M) (N := N)
    (W := fun i => Depot.field j.frame t (Depot.cutWord+i))
    (V := fun i => Depot.field j.frame t (Depot.coinWord+i))
    code.coin code.after hc ret thr (by omega) coin (by omega) pre ra rb rd ha hb he
    (fun i hi => cut.store code.frame (by decide) hi (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
    (fun i hi => toss.store code.frame (by decide) hi (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
  -- The scan reads them back from the memory that holds them.
  have left : m.regs j.loop.left = some (j.frame.base+120) := by
    rw [code.left]
    exact (keep _ (.inl (by unfold Coin.Site.coin;omega))).trans coin
  have right : m.regs j.loop.right = some (j.frame.base+96) := by
    rw [code.right]
    exact (keep _ (.inl (by unfold Coin.Site.thr;omega))).trans thr
  have arrays := Depot.toss (args := args) (heap := heap) (R := fun l =>
      Depot.region j.frame t Depot.coinWord 6 l ∨ Depot.region j.frame t Depot.cutWord 6 l)
    j.loop code.size code.frame toss cut (fun _ h => h)
  obtain ⟨u,second,out,res⟩ := Lex.Order.run (N := N) code.order hc arrays
    (by rw [code.size];exact Coin.value_lt hp ha hb he) (by rw [code.size];exact Cutoff.cutoff_lt _ _)
    safe (line.trans code.pc) left right
  -- The scan depends on no byte that the stores left alone.
  have both := Spec.seq first second.path
    (fun l hl hn => False.elim (hn (hl.elim
      (fun ⟨i,hi,h⟩ => ⟨i,hi,.inr h⟩) (fun ⟨i,hi,h⟩ => ⟨i,hi,.inl h⟩))))
    (fun _ _ _ => rfl)
  have same : (fun l => (∃ i < 6, Depot.field j.frame t (Depot.cutWord+i) l ∨
      Depot.field j.frame t (Depot.coinWord+i) l) ∨ blank l) = wrote j.frame t := by
    funext l
    refine propext ⟨?_,?_⟩
    · rintro (⟨i,hi,h|h⟩|h)
      · exact .inl ⟨i,hi,h⟩
      · exact .inr ⟨i,hi,h⟩
      · exact h.elim
    · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
      · exact .inl ⟨i,hi,.inl h⟩
      · exact .inl ⟨i,hi,.inr h⟩
  have path : Lane ((shape lanes x y z args heap).prog d) t R M N s u (wrote j.frame t) := by
    rw [← same]
    exact Spec.inputs both fun l h => h.elim id fun h => hR l (h.elim .inr .inl)
  refine ⟨u,path,second.safe,second.line,?_,?_⟩
  · rw [bit,← Lex.order_bit]
    exact res
  · intro r hr
    have base := code.base
    have temp : j.loop.temp = j.loop.base+4 := by rw [Lex.Site.temp,code.order.clear];rfl
    refine (out r ?_).trans (keep r ?_)
    · unfold Site.Kept at hr
      unfold Lex.Free
      omega
    · unfold Site.Kept at hr
      unfold Coin.Site.Kept
      omega

/-- The site rejects a coin equal to the cutoff. -/
theorem run_tie (code : Code j d) (ret : j.call.Output o g bucket s)
    (thr : s.regs j.coin.thr = some (j.frame.base+96))
    (coin : s.regs j.coin.coin = some (j.frame.base+120))
    (pre : s.regs j.coin.pre = some p) (ra : s.regs j.coin.a = some a)
    (rb : s.regs j.coin.b = some b) (rd : s.regs j.coin.d = some e)
    (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64) (he : e < 2^64)
    (tie : Coin.value p a b e = Fixed.cutoff g bucket)
    (cut : Depot.Holds j.frame t Depot.cutWord 6 (Fixed.cutoff g bucket) N)
    (toss : Depot.Holds j.frame t Depot.coinWord 6 (Coin.value p a b e) N)
    (hR : ∀ l, wrote j.frame t l → R l) :
    ∃ u, Lane ((shape lanes x y z args heap).prog d) t R M N s u (wrote j.frame t) ∧
      u.fault = false ∧ u.pc = j.stop ∧ u.regs j.flag = some 0 ∧
      ∀ r, j.Kept r → u.regs r = s.regs r := by
  obtain ⟨u,path,safe,line,res,keep⟩ := run (args := args) (heap := heap) (M := M)
    code ret thr coin pre ra rb rd hp ha hb he cut toss hR
  rw [tie,bit_tie] at res
  exact ⟨u,path,safe,line,res,keep⟩

/-! ## A memory that holds both arrays -/

/-- The memory `m` with the cutoff and the coin of every thread in the frame. -/
def image (f : Depot.Frame) (cut coin : ℕ → ℕ → ℕ) (m : Mem) : Mem :=
  Depot.image f Depot.cutWord 6 cut (Depot.image f Depot.coinWord 6 coin m)

theorem image_cut (f : Depot.Frame) (t : Lanes lanes x y z) (cut coin : ℕ → ℕ → ℕ)
    (m : Mem) :
    Depot.Holds f t Depot.cutWord 6 (cut t.1.val t.2.val) (image f cut coin m) :=
  Depot.holds _ _ _ _ _ _

theorem image_coin (f : Depot.Frame) (t : Lanes lanes x y z) (cut coin : ℕ → ℕ → ℕ)
    (m : Mem) :
    Depot.Holds f t Depot.coinWord 6 (coin t.1.val t.2.val) (image f cut coin m) :=
  (Depot.holds _ _ _ _ _ _).far (by decide) _

/-- Outside private memory the two arrays change nothing. -/
theorem image_public (f : Depot.Frame) (cut coin : ℕ → ℕ → ℕ) (m : Mem)
    (h : ¬Depot.Private l) : image f cut coin m l = m l := by
  unfold image
  rw [Depot.image_public _ _ _ _ _ h,Depot.image_public _ _ _ _ _ h]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Compare
