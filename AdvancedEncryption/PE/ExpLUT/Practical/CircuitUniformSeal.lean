import PE.ExpLUT.Practical.CircuitUniformIteration
/-! Hand a final projection to the next kernel. Its length cell is
true exactly on a completed program whose input passed every check. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

namespace Scan
variable (p : Scan) {S : Stage} {x w : List Bool}
def packed := p.fixed+p.q
def guard (m t : ℕ) : Bin :=
  ⟨p.loc m t,p.loc m t+1,Recipe.table (fun x y => x && !y),m+p.packed⟩
def commitState (m t : ℕ) := copy (m+p.fixed) (refs (p.loc m t+1) p.q) ++ [p.guard m t]
def before (m t : ℕ) := p.loop m t ++ p.commitState m t

def done (y : List Bool) := match y with | false::_ => true | _ => false

theorem done_fetch (s : Mem) (h : 0 < n) :
    done (fetch s z n) = (s z && !s (z+1)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [fetch,slice_cons]
    cases s z <;> cases s (z+1) <;> rfl

theorem sep (m t : ℕ) : m+p.packed < p.loc m t := by
  unfold packed loc check size; omega

theorem commitState_keep (s : Mem) (h : i < m+p.fixed) :
    exec (p.commitState m t) s i = s i := by
  rw [commitState,exec_append,exec_cons,exec_nil,Bin.run,Function.update_of_ne,
    copy_keep _ (Or.inl h)]
  unfold guard packed; dsimp; omega

theorem commitState_read (s : Mem) (m t : ℕ) :
    slice (exec (p.commitState m t) s) (m+p.fixed) p.q = slice s (p.loc m t+1) p.q := by
  have l := p.sep m t
  unfold packed at l
  have e := copied_below (xs := refs (p.loc m t+1) p.q) (m+p.fixed) s (by
    intro x hx
    have := (addr_ref hx).1
    rw [len_refs]
    omega)
  rw [len_refs,read_refs] at e
  rw [commitState,exec_append,exec_cons,exec_nil,←e]
  apply slice_eq
  intro i _ hi
  rw [Bin.run,Function.update_of_ne]
  simp only [guard,packed]
  omega

theorem commitState_check (s : Mem) (m t : ℕ) (h : 0 < p.q) :
    exec (p.commitState m t) s (m+p.packed) = done (fetch s (p.loc m t) p.q) := by
  have l := p.sep m t
  unfold packed at l
  rw [commitState,exec_append,exec_cons,exec_nil,Bin.run,guard,done_fetch _ h]
  simp only [Function.update_self]
  rw [copy_keep _ (Or.inr (by rw [len_refs]; omega)),copy_keep _ (Or.inr (by rw [len_refs]; omega))]
  simp

theorem joined (s : Mem) (m t : ℕ) :
    slice (exec (p.commitState m t) s) m p.packed =
      slice s m p.fixed ++ slice s (p.loc m t+1) p.q := by
  rw [←p.commitState_read s m t,←slice_eq (exec (p.commitState m t) s) s
    (z := m) (n := p.fixed) (fun i _ hi => p.commitState_keep _ hi)]
  simp [slice,packed,List.range_add,List.map_map,Nat.add_assoc]

end Scan
end ExpLUTSaved.Uniform.Depth
