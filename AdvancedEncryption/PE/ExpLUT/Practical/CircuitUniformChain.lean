import PE.ExpLUT.Practical.CircuitUniformSeal
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

theorem view_ok (s : Mem) {w : List Bool} (a : ∀ i, i < m → s i = w[i]?.getD false)
    (n : ℕ) (b : s (m+n) = true) : Initial m n (slice s m n) w s := by
  refine ⟨a,?_,by simp [b]⟩
  intro i hi
  rw [List.getElem?_eq_getElem (by simpa using hi),get_slice]; rfl

theorem view_bad (s : Mem) {w : List Bool} (a : ∀ i, i < m → s i = w[i]?.getD false)
    (n : ℕ) (b : s (m+n) = false) : Initial m n (slice s m n ++ [false]) w s := by
  refine ⟨a,?_,by simp [b]⟩
  intro i hi
  rw [List.getElem?_append_left (by simpa using hi),
    List.getElem?_eq_getElem (by simpa using hi),get_slice]; rfl

namespace Scan
variable (p : Scan) {S T : Stage}
def filter (S : Stage) (t : ℕ) (x : List Bool) :=
  if x.length = p.size t then p.iterate S x t else []

def submit (S T : Stage) (t : ℕ) (x w : List Bool) :=
  let y := p.filter S t x
  if done y then T.eval (cut x 0 p.fixed ++ y) w else []

def chain (m t : ℕ) (k : Kernel) : Kernel :=
  {k with ops := p.before m t ++ k.ops}

theorem chain_run (v : p.Valid S) {k : Kernel} (h : Correct k T)
    (n : T.inputBound = p.packed) (bad : ∀ x w, x.length ≠ T.inputBound → T.eval x w = [])
    {x w : List Bool} (l : w.length = T.coinCount) (t : ℕ)
    (init : Initial T.coinCount (p.size t) x w s) :
    (p.chain T.coinCount t k).run s = p.submit S T t x w := by
  let m := T.coinCount
  let u := exec (p.loop m t) s
  let y := exec (p.commitState m t) u
  have a : ∀ i, i < m → y i = w[i]?.getD false := by
    intro i hi
    unfold y u
    rw [p.commitState_keep _ (by omega),p.loop_keep _ _ _ (by unfold loc check; omega),init.coins _ hi]
  have b : y (m+p.packed) = done (p.filter S t x) := (p.commitState_check u m t v.pos).trans
    (congrArg done (p.run v init))
  have q : (p.chain m t k).run s = k.run y := by
    simp only [Kernel.run,chain,before,exec_append,y,u]
  rw [q]
  unfold submit
  dsimp only
  split
  · rename_i g
    rw [h.run (slice y m p.packed) w _ l (by rw [n]; exact view_ok y a _ (b.trans g))]
    have e : x.length = p.size t := by
      by_contra r
      simp [filter,r,done] at g
    have f : slice u m (p.size t) = x := eq_slice _ _ e (fun j hj =>
      (p.loop_keep _ _ _ (by unfold loc check; omega)).trans (init.inputs j hj))
    have r : slice u (p.loc m t+1) p.q = p.filter S t x := by
      have d : fetch u (p.loc m t) p.q = p.filter S t x := p.run v init
      rw [←d] at g
      unfold fetch at d g
      split at d
      · exact d
      · rename_i ne
        simp [ne,done] at g
    have q' := slice_cut (m := m) (a := 0) (b := p.fixed) (n := p.size t) u (by unfold size; omega)
    rw [f,Nat.add_zero] at q'
    rw [show slice y _ _ = _ from p.joined u m t,r,q']
  · rename_i g
    have l' := view_bad y a _ (b.trans (Bool.eq_false_iff.mpr g))
    rw [h.run (slice y m p.packed ++ [false]) w _ l (by rw [n]; exact l')]
    apply bad
    simp [n]

end Scan
end ExpLUTSaved.Uniform.Depth
