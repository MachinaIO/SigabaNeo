import SigabaNeoStd.Lattices.GPU.Run.Switching.Column
import SigabaNeoStd.Lattices.GPU.Run.Switching.Step

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Links between operand expressions and logical locations, including
the distinct forms of the global table address used by nvcc. -/

namespace Pass

def ptr (b : Pass) (j r : ℕ) :=
  match b.tile with
  | .line => Line.ptr b j r
  | .column => Column.ptr b j r

def displacement (b : Pass) :=
  match b.tile with
  | .line => 8*b.half
  | .column => 264*(b.half/32)

def power (b : Pass) (inv : Bool) (c j r : ℕ) :=
  match b.tile with
  | .line => Line.root b j
  | .column => Column.root b inv c j r

theorem atZero (b : Pass) (j : Fin 256) (r : Fin 4) :
    (low32 (b.ptr j r)).toNat = addressOf b.tile (b.place (pid j r) 0) := by
  unfold ptr
  cases h : b.tile with
  | line => simpa only [h,pid] using (Line.addr b h r j).1
  | column => simpa only [h,pid] using (Column.addr b h r j).1

theorem atOne (b : Pass) (j : Fin 256) (r : Fin 4) :
    (low32 (off (b.ptr j r) b.displacement)).toNat =
      addressOf b.tile (b.place (pid j r) 1) := by
  unfold ptr displacement
  cases h : b.tile with
  | line => simpa only [h,pid] using (Line.addr b h r j).2.1
  | column => simpa only [h,pid] using (Column.addr b h r j).2

theorem adjacent (j : Fin 256) (r : Fin 4) :
    (low32 (Pass.s1.ptr j r)).toNat = addressOf .line (2*pid j r) := by
  rw [atZero,first,Nat.add_zero];rfl

theorem power_eq (b : Pass) (inv : Bool) (c : ℕ) (j : Fin 256) (r : Fin 4) :
    b.power inv c j r = u (b.root c (pid j r)) := by
  unfold power
  cases h : b.tile with
  | line =>
    have eq : b.root c (pid j r) = b.root 0 (pid j r) := by simp [Pass.root,h]
    rw [eq]
    exact (Line.addr b h r j).2.2
  | column => exact Column.root_eq b h inv c r j

end Pass

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def tabOff (inv sh : Bool) := 8*(twBase inv + if sh then 4096 else 0)

def twPtr (L : Layout m) (idx : ℕ) (inv sh : Bool) (b : Pass) (root : UInt64) :=
  if b = .s1 then off (tabPtr L idx) (tabOff inv sh)
  else if inv && b.tile == .line then
    off (tabPtr L idx + 65664 + wide root 8) (if sh then 32768 else 0)
  else
    off (u (L.inAddrs m.tab) + shl64 (low32 root + u (49168*idx)) 3) (tabOff inv sh)

private theorem wide8 {i : ℕ} (h : i < 4096) : wide (u i) 8 = u (8*i) := by
  rw [wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : i < 2^32)]
  exact congrArg u (Nat.mul_comm i 8)

private theorem access (L : Layout m) (idx : ℕ) (hi : idx < 2^30) (inv sh : Bool)
    (b : Pass) (k : ℕ) (hk : k < 4096) (one : b = .s1 → k = 0) :
    twPtr L idx inv sh b (u k) = address (u (L.inAddrs m.tab))
      (49168*idx+(twBase inv + (if sh then 4096 else 0) + k)) := by
  unfold twPtr tabPtr address
  split
  · rename_i hb
    rw [one hb,off_eq,UInt64.add_assoc,← UInt64.ofNat_add]
    congr 2
    unfold tabOff
    omega
  · split
    · rename_i hv
      have eq : inv = true := (Bool.and_eq_true _ _).mp hv |>.1
      subst inv
      rw [wide8 hk,off_eq,show (65664:UInt64) = u 65664 by rfl,
        UInt64.add_assoc,UInt64.add_assoc,UInt64.add_assoc,
        ← UInt64.ofNat_add,← UInt64.ofNat_add,← UInt64.ofNat_add]
      congr 2
      cases sh <;> simp [twBase] <;> omega
    · rw [low32_ofNat (by omega),← UInt64.ofNat_add,show (3:UInt64) = u 3 by rfl,
        shl64_ofNat (by omega),off_eq,
        UInt64.add_assoc,← UInt64.ofNat_add]
      congr 2
      unfold tabOff
      omega

theorem Round.weight {inv : Bool} {v : Values} {M N : Mem} {b : Pass}
    (a : Round p P x L t inv b v M N) (r : Fin 4) (sh : Bool) :
    (twPtr L (p.tableFor inv t.1) inv sh b (b.power inv t.1 t.2 r)).toNat =
      (Round.factor p L t inv b r sh).toNat := by
  rw [Pass.power_eq,access _ _ (a.valid.idx.trans_le p.tables_le) _ _ _ _ (b.root_lt _ _)]
  · rfl
  · rintro rfl
    simp [Pass.root,Pass.half,Pass.tile,Nat.mod_one]

end SigabaNeo.Lattices.GPU.Switching
