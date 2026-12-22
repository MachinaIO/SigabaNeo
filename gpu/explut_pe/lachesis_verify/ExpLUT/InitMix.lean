import ExpLUT.InitStore
import ExpLUT.InitReduce

/-! Last addition in the setup, anchor and compact-row paths. The compiler
either reloads the modulus on word zero of each tower or reuses an earlier
modulus register. All input values here are ordinary residues. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

structure Mix where
  ptr : Nat
  off : Nat
  start : Nat
  count : Nat
  data : Nat → Nat
  table : Nat
  reload : Bool

namespace Mix
def first (a : Mix) (j : Nat) := a.start+5*j+(if a.reload then (j+15)/16 else 0)
def fetch (a : Mix) (j : Nat) := a.reload && j%16 == 0
def modulus (a : Mix) (j : Nat) :=
  if a.reload then a.start+81*(j/16)+2 else a.table+81*(j/16)
def last (a : Mix) (j : Nat) := a.first (j+1)-1
def port (a : Mix) : Port := ⟨a.ptr,a.off,a.last,a.count⟩

def setup (a : Mix) (j : Nat) : Code :=
  if a.fetch j then
    [(none,.ld .weak (.sp .global) 8 [a.modulus j] (.disp a.table 64 (↑(8*(j/16)))))]
  else []

def step (a : Mix) (j : Nat) : Code :=
  let d := a.first j
  [(none,.ld .weak (.sp .global) 8 [d] (.disp a.ptr 64 (↑(a.off+8*j)))),
   (none,.alu (.add 64) (d+1) [.reg (a.data j),.reg d])] ++
  a.setup j ++ reduce (a.last j-2) (d+1) (a.modulus j)

def code (a : Mix) (j : Nat) : Nat → Code
  | 0 => []
  | k+1 => a.step j ++ a.code (j+1) k

def Safe (a : Mix) :=
  a.ptr < a.start ∧ a.table < a.start ∧ (∀ j < a.count, a.data j < a.start) ∧
  (a.reload = false → ∀ j < a.count, a.modulus j < a.start)

structure Inputs (a : Mix) (l : Lane) (m : Bytes) (base : Nat) (x y q : Nat → Nat) : Prop where
  safe : a.Safe
  slot : Slot l (base+a.off) a.count
  bytes : HoldsArray (snapshot l.h m) (base+a.off) a.count y
  tableBytes : a.reload = true → ∀ j < a.count,
    HoldsWord (snapshot l.h m) (l.p.cfg+8*(j/16)) (q (j/16)) ∧
    (l.p.cfg+8*(j/16))%8 = 0 ∧ l.p.cfg+8*(j/16) < B ∧
    l.readable (l.p.cfg+8*(j/16))
  bounds : ∀ j < a.count, x j < q (j/16) ∧ y j < q (j/16) ∧ 2*q (j/16) ≤ B

def result (x y q : Nat → Nat) (j : Nat) := (x j+y j)%q (j/16)

structure Live (a : Mix) (l : Lane) (base : Nat) (x q : Nat → Nat) (r : RF) : Prop where
  dest : r a.ptr = some base
  data : ∀ j < a.count, r (a.data j) = some (x j)
  cfg : a.reload = true → r a.table = some l.p.cfg
  cached : a.reload = false → ∀ j < a.count, r (a.modulus j) = some (q (j/16))

variable {a : Mix} {l : Lane} {m : Bytes} {base j k : Nat} {x y q : Nat → Nat} {r s : RF}

theorem mono (a : Mix) {j k : Nat} (le : j ≤ k) : a.first j ≤ a.first k := by
  unfold first; split <;> omega

theorem geom (a : Mix) (j : Nat) :
    a.start ≤ a.first j ∧ a.first j+4 ≤ a.last j ∧ a.last j < a.first (j+1) ∧
    (a.fetch j → a.modulus j = a.first j+2 ∧ a.last j = a.first j+5) ∧
    (a.fetch j = false → a.last j = a.first j+4) := by
  cases hr : a.reload <;> simp [first,last,fetch,modulus,hr] <;> omega

theorem Live.keep (h : a.Live l base x q r) (ok : a.Safe) (below : Below r s a.start) :
    a.Live l base x q s := by
  refine ⟨(below _ ok.1).trans h.dest,fun j hj => (below _ (ok.2.2.1 _ hj)).trans (h.data _ hj),
    fun b => (below _ ok.2.1).trans (h.cfg b),fun b j hj =>
      (below _ (ok.2.2.2 b _ hj)).trans (h.cached b _ hj)⟩

def LoadedQ (a : Mix) (q : Nat → Nat) (j : Nat) (r : RF) :=
  a.fetch j = false → a.modulus j < a.first j ∧ r (a.modulus j) = some (q (j/16))

theorem initial (h : a.Live l base x q r) (ok : a.Safe) (pos : 0 < a.count) :
    a.LoadedQ q 0 r := by
  intro no
  have b : a.reload = false := by simpa [fetch] using no
  exact ⟨Nat.lt_of_lt_of_le (ok.2.2.2 b 0 pos) (a.geom 0).1,h.cached b 0 pos⟩

theorem following (h : a.Live l base x q r) (ok : a.Safe) (next : j+1 < a.count)
    (lower : a.modulus j < a.first (j+1)) (got : r (a.modulus j) = some (q (j/16))) :
    a.LoadedQ q (j+1) r := by
  intro no
  cases b : a.reload
  · exact ⟨Nat.lt_of_lt_of_le (ok.2.2.2 b _ next) (a.geom _).1,h.cached b _ next⟩
  · have same : (j+1)/16 = j/16 := by simp [fetch,b] at no; omega
    simpa only [modulus,same] using And.intro lower got

theorem loadQ (data : a.Inputs l m base x y q) (live : a.Live l base x q r)
    (ready : a.LoadedQ q j r) (hj : j < a.count)
    (ru : Below r s (a.first j)) :
    ∃ t, Block (l.w m) s (a.setup j) t ∧ Below s t (a.first j+2) ∧
      a.modulus j < a.last j-2 ∧ t (a.modulus j) = some (q (j/16)) := by
  obtain ⟨before,lo,_,on,_⟩ := a.geom j
  cases b : a.fetch j
  · obtain ⟨lt,eq⟩ := ready b
    rw [setup,ite_eq_right (by simp [b])]
    exact ⟨s,Block.nil,fun _ _ => rfl,by omega,(ru _ lt).trans eq⟩
  · obtain ⟨modEq,lastEq⟩ := on b
    have yes : a.reload = true := by simp only [fetch,Bool.and_eq_true] at b; exact b.1
    obtain ⟨⟨small,bytes⟩,al,fit,read⟩ := data.tableBytes yes j hj
    have addr := (ru _ (Nat.lt_of_lt_of_le data.safe.2.1 before)).trans (live.cfg yes)
    rw [setup,ite_eq_left b]
    refine ⟨put s (a.modulus j) (q (j/16)),Block.cons
      (ld (l := l) (m := m) (off := 8*(j/16)) addr rfl fit al read small bytes) Block.nil,
      ?_,by omega,put_same ..⟩
    intro t ht
    exact put_lt _ _ (by omega)

theorem one (data : a.Inputs l m base x y q) (live : a.Live l base x q r)
    (ready : a.LoadedQ q j r) (hj : j < a.count) :
    ∃ t, Block (l.w m) r (a.step j) t ∧ Below r t (a.first j) ∧
      a.modulus j < a.first (j+1) ∧ t (a.modulus j) = some (q (j/16)) ∧
      t (a.last j) = some (result x y q j) := by
  obtain ⟨before,lo,hi,_⟩ := a.geom j
  obtain ⟨left,right,small⟩ := data.bounds j hj
  obtain ⟨_,al,fit,_,read⟩ := data.slot.word hj
  obtain ⟨ys,bytes⟩ := data.bytes j hj
  let d := a.first j
  let u := put r d (y j)
  let s := put u (d+1) (x j+y j)
  have b₁ : Cycle (l.w m) r
      (none,.ld .weak (.sp .global) 8 [d] (.disp a.ptr 64 (↑(a.off+8*j)))) u :=
    ld (l := l) (m := m) (off := a.off+8*j) live.dest (Nat.add_assoc _ _ _).symm fit al read ys bytes
  have b₂ : Cycle (l.w m) u
      (none,.alu (.add 64) (d+1) [.reg (a.data j),.reg d]) s :=
    add64 ((put_lt _ _ (Nat.lt_of_lt_of_le (data.safe.2.2.1 j hj) before)).trans
      (live.data j hj)) (put_same ..) (by omega)
  have keep : Below r s d := by
    intro z hz
    exact (put_lt _ _ (by omega : z < d+1)).trans (put_lt _ _ hz)
  obtain ⟨t,load,preserve,qlo,tq⟩ := loadQ data live ready hj keep
  have tsum : t (d+1) = some (x j+y j) :=
    (preserve _ (Nat.lt_succ_self _)).trans (put_same ..)
  change d+4 ≤ a.last j at lo
  obtain ⟨z,math,rest,ans⟩ := normalize (w := l.w m) tsum tq
    (by omega : d+1 < a.last j-2) qlo (by omega) (by omega) (by omega)
  refine ⟨z,((Block.cons b₁ (Block.cons b₂ Block.nil)).append load).append math,
    ?_,by omega,(rest _ qlo).trans tq,?_⟩
  · intro k hk
    change k < d at hk
    exact (rest _ (by omega)).trans ((preserve _ (by omega : k < d+2)).trans (keep k hk))
  · rw [show a.last j-2+2 = a.last j by omega] at ans
    exact ans

end Mix
end ExpLUT.InitPTX
