import PE.ExpLUT.Practical.CircuitUniformBlockSize
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FinitePE
open ExpLUTSaved.EncNet (Frame)
open Param (FrameP Pins)
section
variable {m n u v r : ℕ} {c : Codec B}
theorem top (x : Recipe.Step r) : (Bin.of x).top ≤ r :=
  max_le (max_le (Nat.le_of_lt_succ x.a.addr.isLt) (Nat.le_of_lt_succ x.b.addr.isLt))
    (Nat.le_of_lt_succ x.dst.isLt)

theorem ref_le (x : Recipe.Source r) : (Ref.of x).addr ≤ r := Nat.le_of_lt_succ x.addr.isLt

theorem limits_body {w : Pins A v} {f : FrameP A m n → Option B}
    (p : Build (Param.init m n w) u (Encoded c) f) (a : A) :
    Limits (Param.body p) u (width m n v+u) c.bits := by
  obtain ⟨D,l,b,y,⟨os,h⟩,e⟩ := p
  refine ⟨?_,?_,ref_le _,?_,?_⟩
  · simpa only [Param.body,Param.code,List.length_map] using l.bound
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact top _
  · let t : FrameP A m n := (a,⟨List.replicate m false,by simp⟩,⟨[]⟩)
    simpa only [Param.body,outputs,List.length_map,c.code.length] using (congrArg List.length (h t)).le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ref_le _

theorem limits_emit {f : Frame m n → Option B}
    (p : Build (EncNet.initial m n) u (Encoded c) f) :
    Limits (Kernel.of (Uniform.emit p)) u (width m n u) c.bits := by
  obtain ⟨D,l,b,y,⟨os,h⟩,e⟩ := p
  refine ⟨?_,?_,ref_le _,?_,?_⟩
  · simpa only [Kernel.of,Uniform.emit,List.length_map] using l.bound
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact top _
  · let t : Frame m n := (⟨List.replicate m false,by simp⟩,⟨[]⟩)
    simpa only [Kernel.of,Uniform.emit,outputs,List.length_map,c.code.length] using
      (congrArg List.length (h t)).le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ref_le _

theorem limits_probe {w : Pins A v} {f : A → Batch.Flags m}
    (p : Param.Network w m n u f) :
    let t := probe p.test
    t.1.length ≤ u ∧ (∀ x ∈ t.1, x.top ≤ width m n v+u) ∧ t.2.length ≤ m ∧
    ∀ x ∈ t.2, x.addr ≤ width m n v+u := by
  refine ⟨?_,?_,List.length_ofFn.le,?_⟩
  · simpa only [probe,Param.Network.test,Param.code,List.length_map] using p.2.1.bound
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact top _
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ref_le _

end

theorem radius (a : PolyCost m d) (b : PolyCost n d) (c : PolyCost u d) :
    PolyCost (fun i => width (m i) (n i) (u i)) d :=
  (((a.add b).add (cn 1)).add c).weaken (by simp)

theorem body {x : ℕ → Kernel} {l : ℕ → ℕ}
    (a : PolyCost m d) (b : PolyCost n d) (c : PolyCost u d) (q : PolyCost v d) (o : PolyCost l d)
    (h : ∀ i, Limits (x i) (u i) (width (m i) (n i) (v i)+u i) (l i)) :
    Short encBlock (fun i => ⟨m i,n i,x i⟩) (2*d) :=
  pair ((unary a).raise (by omega)) (pair ((unary b).raise (by omega))
    (kernel c (((radius a b q).add c).weaken (by simp)) o h))

theorem program {x : ℕ → Kernel} {l : ℕ → ℕ}
    (a : PolyCost m d) (b : PolyCost n d) (c : PolyCost u d) (o : PolyCost l d)
    (h : ∀ i, Limits (x i) (u i) (width (m i) (n i) (u i)) (l i)) :
    Short encBlock (fun i => ⟨m i,n i,x i⟩) (2*d) :=
  pair ((unary a).raise (by omega)) (pair ((unary b).raise (by omega)) (kernel c (radius a b c) o h))

theorem check {x : ℕ → Probe}
    (a : PolyCost m d) (b : PolyCost n d) (c : PolyCost u d) (q : PolyCost v d)
    (h : ∀ i, let t := x i
              let w := width (m i) (n i) (v i)+u i
              t.1.length ≤ u i ∧ (∀ z ∈ t.1, z.top ≤ w) ∧ t.2.length ≤ m i ∧
                ∀ z ∈ t.2, z.addr ≤ w) :
    Short encProbe x (2*d) := by
  have j := (((radius a b q).add c).weaken (b := d) (by simp))
  exact pair (ops c j (fun i => (h i).1) (fun i => (h i).2.1))
    (refs a j (fun i => (h i).2.2.1) (fun i => (h i).2.2.2))

end Size
end ExpLUTSaved.Uniform.Portable
