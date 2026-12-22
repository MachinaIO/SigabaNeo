import PE.ExpLUT.Practical.CircuitUniformSlices
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

theorem range_same (x y : List Bool) (j b n : ℕ)
    (e : ∀ i : Fin n, cut x (j+i.val*b) b = cut y (j+i.val*b) b) :
    cut x j (n*b) = cut y j (n*b) := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [Nat.succ_mul,←cut_adj,←cut_adj,ih (fun i => e i.castSucc),e ⟨n,Nat.lt_succ_self _⟩]

namespace View
variable (V : View p α)
theorem reconstruct {x : List Bool} {a : α} {F : ProgramAt p t}
    (len : x.length = (scan h V).size t) (e : Parts h V t x a F) :
    x = (external V t).code.enc (a,F) := by
  let y := (external V t).code.enc (a,F)
  have u := parts h V a F
  have b : cut x 0 V.code.bits = cut y 0 V.code.bits := e.head.trans u.head.symm
  have d : cut x V.code.bits (t+1) = cut y V.code.bits (t+1) := e.depth.trans u.depth.symm
  have a₁ := range_same x y (V.code.bits+(t+1)) (p.ell+1) t fun i =>
    (e.reads i).trans (u.reads i).symm
  have a₂ := range_same x y (V.code.bits+(t+1)+t*(p.ell+1)) (rowSize p) t fun i =>
    (e.rows i).trans (u.rows i).symm
  have k := congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) b d) a₁) a₂
  have combine (z : List Bool) :
      cut z 0 V.code.bits ++ cut z V.code.bits (t+1) ++ cut z (V.code.bits+(t+1)) (t*(p.ell+1)) ++
        cut z (V.code.bits+(t+1)+t*(p.ell+1)) (t*rowSize p) = cut z 0 ((scan h V).size t) := by
    have q (a b : ℕ) : cut z 0 a ++ cut z a b = cut z 0 (a+b) := by
      simpa only [Nat.zero_add] using cut_adj z 0 a b
    rw [q,q,q]; rfl
  rw [combine,combine] at k
  have ly : y.length = (scan h V).size t := ((external V t).code.length _).trans (size_eq h V t)
  simpa only [cut,List.drop_zero,List.take_of_length_le len.le,List.take_of_length_le ly.le] using k

end View
end ExpLUTSaved.Uniform.Depth
