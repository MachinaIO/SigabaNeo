import SigabaNeoStd.GPU.PTX.Grid.Pointwise
import SigabaNeoStd.GPU.PTX.Block.Division

/-! The runtime kernels use the X dimension of the grid for the loop stride. -/
namespace SigabaNeo.Lattices.GPU.Runtime.Lanes
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false

def entryRegs {n : ℕ} (t : Pointwise.Id n) : SymRegs :=
  [(0,u t.1),(1,256),(2,u t.2),(3,u (Grid.blocksFor n).toNat)]

def order : List Lachesis.PTX.SReg := [.ctaid .x, .ntid .x, .tid .x, .nctaid .x]

theorem starts {d : KDecoded} (hs : d.sregs = order) (n : ℕ) (ℓ : KLaunch) (t : Pointwise.Id n) :
    Abs (((Grid.resize ℓ (Grid.blocksFor n)).prog d).env t).start 0 (entryRegs t) := by
  unfold order at hs
  have hc : t.1.val < (Grid.blocksFor n).toNat := by have := t.1.isLt; omega
  have hb := (Grid.blocksFor n).toNat_lt
  have ht : t.2.val < 256 := t.2.isLt
  refine ⟨rfl, rfl, ?_⟩
  intro r v hv
  match r with
  | 0 =>
    have e : u t.1.val = v := Option.some.inj hv
    subst v
    simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
    change some (t.1.val % (Grid.blocksFor n).toNat) = some (u t.1.val).toNat
    rw [Nat.mod_eq_of_lt hc, toNat_ofNat_lt (by omega)]
  | 1 =>
    have e : (256 : UInt64) = v := Option.some.inj hv
    subst v
    simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
    rfl
  | 2 =>
    have e : u t.2.val = v := Option.some.inj hv
    subst v
    simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
    change some (t.2.val % 256) = some (u t.2.val).toNat
    rw [Nat.mod_eq_of_lt ht, toNat_ofNat_lt (by omega)]
  | 3 =>
    have e : u (Grid.blocksFor n).toNat = v := Option.some.inj hv
    subst v
    simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
    rw [toNat_ofNat_lt (by omega)]
    rfl
  | _ + 4 => cases hv

theorem laneIndex {n : ℕ} (t : Pointwise.Id n) :
    wide (u t.1) 256 + low32 (u t.2) = u (index t) := by
  have hc : t.1.val < 2^32 := by
    have := (Grid.blocksFor n).toNat_lt
    have h := t.1.isLt
    omega
  rw [low32_ofNat (by omega),wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hc,
    ← UInt64.ofNat_add]
  rfl

def stride (n : ℕ) := (Grid.blocksFor n).toNat*256

theorem step (n : ℕ) : low32 (u (Grid.blocksFor n).toNat) * low32 256 = u (stride n) := by
  unfold u stride
  rw [low32_ofNat (Grid.blocksFor n).toNat_lt, UInt64.ofNat_mul]
  rfl

theorem stop {n i : ℕ} (limit : n ≤ (2^31-1)*256) (hi : i < n) :
    (if (u i + u (stride n)).toNat < (u n).toNat then (1:UInt64) else 0) = 0 := by
  have := Grid.blocks_exact limit
  unfold u stride
  rw [← UInt64.ofNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  exact ite_eq_right (by omega)

end SigabaNeo.Lattices.GPU.Runtime.Lanes
