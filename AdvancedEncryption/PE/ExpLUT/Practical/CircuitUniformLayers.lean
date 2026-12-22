import PE.ExpLUT.Practical.CircuitUniformScan
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

namespace Scan
variable (p : Scan) {S : Stage}

theorem read_args (s : Mem) (m : ℕ) (h : i < t) :
    read (exec (equal (m+p.fixed) (p.work m t-1) (msbBits (t+1) (i+1))) s)
      (p.args m t i) = p.arg (slice s m (p.size t)) t i (slice s (p.loc m t+1) p.q) := by
  obtain ⟨a,b,c⟩ := p.positions h
  let y := exec (equal (m+p.fixed) (p.work m t-1) (msbBits (t+1) (i+1))) s
  have e {j k : ℕ} (l : j+k ≤ p.work m t-1) : slice y j k = slice s j k :=
    slice_eq _ _ fun i _ hi => equal_keep _ _ _ (by omega)
  have d := equal_run (a := m+p.fixed) (z := p.work m t-1) s (msbBits (t+1) (i+1))
    (by rw [length_msbBits]; unfold work loc check; omega)
  rw [length_msbBits] at d
  simp only [arg,args,read_cat,read_one,read_refs,slice_cut _ a,slice_cut _ b,slice_cut _ c,
    slice_cut _ (show 0+p.fixed ≤ p.size t by omega),Nat.add_zero]
  change slice y m p.fixed ++ (decide (i=0) :: y (p.work m t-1) ::
    (slice y _ _ ++ slice y _ _ ++ slice y _ _)) = _
  rw [show y _ = _ from d,e (by unfold work loc check; omega),
    e (by unfold work loc check; omega),e (by unfold work loc check; omega),
    e (by unfold work; omega)]

theorem step (v : p.Valid S) (s : Mem) (m : ℕ) (h : i < t) :
    fetch (exec (p.layer m t i) s) (p.loc m t) p.q =
      p.act S (slice s m (p.size t)) t (fetch s (p.loc m t) p.q) i := by
  have e := invoke_run (z := p.loc m t) (r := p.work m t) (l := p.args m t i)
    (exec (equal (m+p.fixed) (p.work m t-1) (msbBits (t+1) (i+1))) s)
    (by rw [v.len]; unfold work; omega) (p.bound m h)
    v.correct v.zero (v.input.trans (p.arg_len _ _ _).symm)
  rw [v.len,equal_keep _ _ _ (by unfold work; omega),p.read_args s m h] at e
  rw [layer,exec_append,e]
  have a : slice s (p.loc m t+1) p.q ≠ [] := by
    intro b
    have := congrArg List.length b
    simp only [length_slice,List.length_nil] at this
    exact v.pos.ne' this
  cases hs : s (p.loc m t) <;> simp [act,fetch,hs,a]

theorem layers (v : p.Valid S) (s : Mem) (m t : ℕ) (l : List ℕ) (h : ∀ i ∈ l, i < t) :
    fetch (exec (l.flatMap (p.layer m t)) s) (p.loc m t) p.q =
      l.foldl (p.act S (slice s m (p.size t)) t) (fetch s (p.loc m t) p.q) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,exec_append,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),
      p.step v s m (h i (by simp)),slice_eq _ s (fun j _ hj => p.keep _ _ _ _ (by unfold loc check; omega))]
    rfl

end Scan
end ExpLUTSaved.Uniform.Depth
