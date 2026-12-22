import VerifiedGate.Code

/-! The concrete CUDA launch, parameter widths and output allocation. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Every host call refers to one fresh, aligned eight-byte result buffer.
Its address may be anywhere in the 64-bit global address space. -/
structure Address where
  val : Nat
  high : val + 8 ≤ 2^64
  aligned : val % 8 = 0

def alloc (a : Address) : Alloc := ⟨a.val,8,fun _ => some 0⟩

def launch (a : Address) (p : Packet) : KLaunch :=
  { grid := (1,1,1), block := (1,1,1), dyn := 0,
    args := p.args a.val, allocs := [alloc a] }

def outputBytes := (List.range 8).map (Loc.heap 0)

variable {a : Address} {p : Packet}

theorem no_generic (c t n : Nat) (K : Clusters) :
    (kernel.vars 0).locateIn K c t .generic 1 n = none := by
  rw [Vars.locateIn_generic]
  split_ifs <;> rfl

theorem addr_lt (a : Address) : a.val < 2^64 := by
  have := a.high
  omega

theorem admits (hp : p.Valid) (a : Address) : (launch a p).Admits kernel := by
  rcases hp with ⟨ha,hx,hy,hl,hu⟩
  have hb := addr_lt a
  refine ⟨by change 1 < (2:Nat)^31 ∧ 1 ≤ 65535 ∧ 1 ≤ 65535; decide,
    by change (1:Nat) ≤ 1024 ∧ 1 ≤ 1024 ∧ 1 ≤ 64; decide,
    rfl, ?_, ?_, ?_, ?_, .nil, (fun _ h => by cases h), rfl, rfl⟩
  · intro q n h
    change (q,n) ∈ params.zip (p.args a.val) at h
    simp only [params,Packet.args,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,
      List.not_mem_nil,or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals simp only [parameter]; omega
  · intro A h
    obtain rfl := List.mem_singleton.mp (show A ∈ [alloc a] from h)
    exact a.high
  · intro k j A B hk hj hn
    have h₁ := (List.getElem?_eq_some_iff.mp hk).choose
    have h₂ := (List.getElem?_eq_some_iff.mp hj).choose
    change k < 1 at h₁
    change j < 1 at h₂
    omega
  · exact fun _ _ c t n _ _ => no_generic c t n _

theorem aligned_result (a : Address) (p : Packet) (c t : Nat) :
    ((launch a p).env kernel c t).bytes (.sp .global) 8 8 a.val = some outputBytes := by
  let L := launch a p
  have loc (m : Nat) (hm : a.val ≤ m) (hb : m < a.val+8)
      (k : Nat) (hk : m%k = 0) :
      (L.env kernel c t).locate (.sp .global) k m = some (.heap 0 (m-a.val)) := by
    change L.allocLoc k m = _
    simp [KLaunch.allocLoc,L,launch,alloc,hk,hm,hb]
  have zero := loc a.val le_rfl (by omega) 8 a.aligned
  have here (i : Nat) (hi : i < 8) :
      (L.env kernel c t).locate (.sp .global) 1 (a.val+i) = some (.heap 0 i) := by
    simpa only [Nat.add_sub_cancel_left] using loc (a.val+i) (by omega) (by omega) 1 (Nat.mod_one _)
  have first := here 0 (by decide)
  rw [Nat.add_zero] at first
  simp only [Nat.sub_self] at zero
  change (L.env kernel c t).bytes (.sp .global) 8 8 a.val = some outputBytes
  simp [Env.bytes,zero,outputBytes,List.range_succ,here,first]

#print axioms admits
#print axioms aligned_result

end VerifiedGate
