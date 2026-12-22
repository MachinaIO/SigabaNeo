import PE.ExpLUT.Practical.CircuitUniformScanTime
/-! Replace the fixed-input reader in the terminal book with the variable
reader and the projection pass. The retry expansion itself is unchanged. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
variable {α β : Type} {E : α ↪ List Bool} {D : β ↪ List Bool}
variable {f g : α → List Bin} {d e l : α → ℕ}

open Assembler (unary Op)
theorem once_stream (m n : ℕ) (k : Kernel) (r : ℕ) :
    unfoldBook (once m n k) r = k.stream m n := by
  unfold unfoldBook once
  dsimp only
  rw [render_pre,render_finish]
  simp [render,move_zero,Kernel.stream]

theorem reader_pt (u : Num E d) (v : Num E e) :
    ComputableTidilyInPolyTime (fun i => inputBits (d i) (e i)) E encBits := by
  unfold inputBits
  unfold Num at *
  refine bitsAppend (bitsAppend (const _) ?_) (bitsAppend (const _) (unary_pt.comp (by fun_prop)))
  apply flatMapToBitsWithInput (enc := encUnary)
  · exact range.comp v
  · exact bitsAppend (const _) (unary_pt.comp (by fun_prop))

namespace Scan
variable (p : Scan)
def link (m t : ℕ) (c : Call) : List Bool :=
  let z := (unfoldBook c.1 c.2).drop (inputBits m p.packed).length
  let u := inputBits m (p.size t) ++ ((p.before m t).flatMap Bin.bits ++ z)
  unary m ++ unary (m+p.size t+1+u.length) ++ u

theorem link_eq {k : Kernel} {c : Call} (t : ℕ)
    (h : unfoldBook c.1 c.2 = k.stream m p.packed) :
    p.link m t c = (p.chain m t k).packet m (p.size t) := by
  simp [link,h,Kernel.stream,Kernel.packet,Kernel.fileSize,chain,Kernel.body,
    Uniform.width,List.flatMap_append,List.append_assoc]

theorem link_pt (u : Num E d) (v : Num E e) {c : α → Call}
    (a : ComputableTidilyInPolyTime c E encCall) :
    ComputableTidilyInPolyTime (fun i => p.link (d i) (e i) (c i)) E encBits := by
  have z := bitsDropWithInput (unfold_pt.comp a) (length_bits_comp (reader_pt u (const p.packed)))
  have n : Num E (fun i => p.size (e i)) := by
    unfold Num at *
    unfold size
    fun_prop
  have r := bitsAppend (reader_pt u n) (bitsAppend (show ComputableTidilyInPolyTime
    (fun i => (p.before (d i) (e i)).flatMap Bin.bits) E encBits from p.before_pt u v) z)
  have w := unary_add.comp (prod (unary_add.comp (prod u n)) (const 1))
  exact bitsAppend (bitsAppend (unary_pt.comp u)
    (unary_pt.comp (unary_add.comp (prod w (length_bits_comp r))))) r

theorem link_ok {k : Kernel} {c : Call} {S T : Stage} (v : p.Valid S) (h : Correct k T)
    (n : T.inputBound = p.packed) (bad : ∀ x w, x.length ≠ T.inputBound → T.eval x w = [])
    (a : unfoldBook c.1 c.2 = k.stream T.coinCount p.packed)
    (x w : List Bool) (l : w.length = T.coinCount) (t : ℕ) :
    eval x (Assembler.decode (p.link T.coinCount t c)).gates w = p.submit S T t x w := by
  rw [p.link_eq t a]
  let d : ExpLUTSaved.EncNet.Frame T.coinCount (p.size t) := (⟨w,l⟩,⟨x⟩)
  exact (packet_eval _ d).trans (p.chain_run v h n bad l t (initial_store _ d))

end Scan
end ExpLUTSaved.Uniform.Depth
