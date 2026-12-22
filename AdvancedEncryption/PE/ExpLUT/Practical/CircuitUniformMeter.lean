import PE.ExpLUT.Practical.CircuitUniformWireCost

/-! Pointwise numerical bounds, independent of the existential degrees
in the general polynomial-time library. We count actual serialized bits,
including unary addresses, length guards and allocation headers. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Portable Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

theorem lists (E : A ↪ List Bool) (l : List A) :
    l.length ≤ (encList E l).length ∧ ∀ a ∈ l, (E a).length ≤ (encList E l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
    constructor
    · omega
    intro y h
    rcases h with rfl|h
    · omega
    have := ih.2 y h
    omega

structure FitsKernel (k : Kernel) (n : ℕ) : Prop where
  ops : k.ops.length ≤ n
  out : k.out.length ≤ n
  gates : ∀ x ∈ k.ops, x.top ≤ n
  flag : k.flag.addr ≤ n
  refs : ∀ x ∈ k.out, x.addr ≤ n

theorem ops {l : List Bin} (e : (encOps l).length ≤ n) :
    l.length ≤ n ∧ ∀ x ∈ l, x.top ≤ n := by
  obtain ⟨c,h⟩ := lists encBin l
  refine ⟨c.trans e,?_⟩
  intro x m
  have a := (h x m).trans e
  change ((encPair encUnary (encPair encUnary (encPair encTruth (encUnary)))) (x.a,x.b,x.fn,x.dst)).length ≤ n at a
  simp only [length_encPair,encUnary_apply,List.length_replicate] at a
  unfold Bin.top; omega

theorem ref {x : Ref} (e : (encRef x).length ≤ n) : x.addr ≤ n := by
  change ((encPair encUnary (encLiteral)) (x.addr,x.lit)).length ≤ n at e
  simp only [length_encPair,encUnary_apply,List.length_replicate] at e
  omega

theorem refs {l : List Ref} (e : (encRefs l).length ≤ n) :
    l.length ≤ n ∧ ∀ x ∈ l, x.addr ≤ n := by
  obtain ⟨c,h⟩ := lists encRef l
  exact ⟨c.trans e,fun x a => ref ((h x a).trans e)⟩

theorem kernel {k : Kernel} (e : (encKernel k).length ≤ n) : FitsKernel k n := by
  change ((encPair encOps (encPair encRef (encRefs))) (k.ops,k.flag,k.out)).length ≤ n at e
  simp only [length_encPair] at e
  obtain ⟨c,g⟩ := ops (l := k.ops) (n := n) (by omega)
  obtain ⟨d,h⟩ := refs (l := k.out) (n := n) (by omega)
  exact ⟨c,d,g,ref (by omega),h⟩

structure FitsScan (p : Depth.Scan) (n : ℕ) : Prop where
  fixed : p.fixed ≤ n
  row : p.row ≤ n
  col : p.col ≤ n
  seed : p.q ≤ n
  body : FitsKernel p.kernel n

theorem scan {p : Depth.Scan} (e : (encScan p).length ≤ n) : FitsScan p n := by
  change ((encPair encUnary (encPair encUnary (encPair encUnary (encPair encBits (encKernel))))) (p.fixed,p.col,p.row,p.seed,p.kernel)).length ≤ n at e
  simp only [length_encPair,encUnary_apply,List.length_replicate,encBits_apply] at e
  change 2*p.fixed+1+(2*p.col+1+(2*p.row+1+(2*p.q+1+(encKernel p.kernel).length))) ≤ n at e
  exact ⟨by omega,by omega,by omega,by omega,kernel (by omega)⟩

structure FitsBlock (p : Block) (n : ℕ) : Prop where
  coins : p.coins ≤ n
  inputs : p.inputs ≤ n
  body : FitsKernel p.body n

theorem block {p : Block} (e : (encBlock p).length ≤ n) : FitsBlock p n := by
  change ((encPair encUnary (encPair encUnary (encKernel))) (p.coins,p.inputs,p.body)).length ≤ n at e
  simp only [length_encPair,encUnary_apply,List.length_replicate] at e
  exact ⟨by omega,by omega,kernel (by omega)⟩

structure FitsProbe (p : Probe) (n : ℕ) : Prop where
  ops : p.1.length ≤ n
  gates : ∀ x ∈ p.1, x.top ≤ n
  out : p.2.length ≤ n
  refs : ∀ x ∈ p.2, x.addr ≤ n

theorem probe {p : Probe} (e : (encProbe p).length ≤ n) : FitsProbe p n := by
  rw [encProbe,length_encPair] at e
  obtain ⟨c,g⟩ := ops (l := p.1) (n := n) (by omega)
  obtain ⟨d,h⟩ := refs (l := p.2) (n := n) (by omega)
  exact ⟨c,g,d,h⟩

structure FitsKey (k : Key) (n : ℕ) : Prop where
  scan : FitsScan k.scan n
  front : k.schedules.front ≤ n
  gap : k.schedules.gap ≤ n
  col : k.schedules.col ≤ n
  pick : FitsProbe k.schedules.pick n
  column : FitsProbe k.schedules.column n
  basic : FitsBlock k.basic n
  zero : FitsBlock k.none n
  indexed : FitsBlock k.indexed n
  rows : FitsBlock k.rows n

theorem key {k : Key} (e : (encKey k).length ≤ n) : FitsKey k n := by
  change ((encPair encScan (encPair encSchedules (encPair encBlock (encPair encBlock (encPair encBlock (encBlock)))))) (k.scan,k.schedules,k.basic,k.none,k.indexed,k.rows)).length ≤ n at e
  simp only [length_encPair] at e
  have p : (encSchedules k.schedules).length ≤ n := by omega
  change ((encPair encUnary (encPair encUnary (encPair encUnary (encPair encProbe encProbe))))
    (k.schedules.front,k.schedules.gap,k.schedules.col,k.schedules.pick,k.schedules.column)).length ≤ n at p
  simp only [length_encPair,encUnary_apply,List.length_replicate] at p
  exact ⟨scan (by omega),by omega,by omega,by omega,probe (by rw [encProbe,length_encPair]; omega),probe (by rw [encProbe,length_encPair]; omega),
    block (by omega),block (by omega),block (by omega),block (by omega)⟩

end Meter
end ExpLUTSaved.Uniform
