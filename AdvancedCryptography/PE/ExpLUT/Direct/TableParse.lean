import PE.ExpLUT.Direct.TableEntries

/-! All TableParse outputs, including zero states, zero layers and empty ports. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit.Direct.Kernels
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
open AdvancedCryptography.PE.BranchingProgram Growing
namespace Tables
open TableSpec

variable {s t b n v l i j : Nat} {x : Bus} {bs : List Bool}

private theorem zeros_out (n b p : Nat) (x : Bus) :
    portOut n b ((constant 0).run x) p = zeros n := by
  apply portOut_eq (by simp [zeros]) (by simp [zeros])
  intro j hj i hi
  simp [constant_run,zeros,List.getD,hj]

private theorem rows_out (n b : Nat) (a x y : Bus) :
    portOut n b (append 1 a (append (n*b) x y)) 1 = portOut n b x := by
  apply List.map_congr_left
  intro j hj
  apply bits_eq
  intro i hi
  rw [Nat.add_assoc,append_right,append_left (word_index (List.mem_range.mp hj) hi),Nat.zero_add]

private theorem mode_out (a x : Bus) (d t : Nat) :
    portOut (t+1) 1 (append 1 a (append d x
      ((wires (fun i => .lit (i+1=t+1))).run a))) (1+d) =
      (List.range (t+1)).map fun j => if j=t then 1 else 0 := by
  apply List.map_congr_left
  intro j _
  simp [bits,wires_run,Nat.add_assoc,append_right,Pin.read,Bool.toNat]

def outputs (t b : Nat) (y : Bus) :=
  [portOut 1 1 y,portOut (t*2^b) b y 1,portOut t 1 y (1+t*2^b*b)]

theorem success (hs : 0 < s) (t b : Nat) (hl : l < 2^v) (len : bs.length = n)
    (data : ∀ i < n, x i = stream bs i) (hx : Holds x n v l) :
    outputs (t+1) b ((table s b (t+1) n v).run x) = tableParse s b (t+1) (bs.take l) := by
  let a := tableAddress s
  let r := 2^a
  let d := t*r*a+r
  let z := (tableInput n v).run x
  let y := (tableCanonical s a t n).run z
  let u := append d y z
  let flag := (tableCheck d n v).run u
  let rows := (tableEntries s a b t).run u
  let mode := (wires (fun i => .lit (i+1=t+1))).run u
  have hp := prepare hl len data hx
  have hy : ∀ i < d, y i = stream (canonical hs t (bs.take l)) i := reconstruct hs t hp
  have hu : ∀ i < d, u i = stream (canonical hs t (bs.take l)) i := by
    intro i hi
    exact (append_left hi).trans (hy i hi)
  have hf : flag 0 = decide (canonical hs t (bs.take l) = bs.take l) :=
    check hp _ (size hs t _) hy
  have hmo : portOut (t+1) 1 (append 1 flag (append ((t+1)*2^b*b) rows mode))
      (1+(t+1)*2^b*b) = (List.range (t+1)).map fun j => if j=t then 1 else 0 :=
    mode_out flag rows _ t
  have he : portOut ((t+1)*2^b) b rows = _ := entries hs b hu
  rw [table,ite_eq_right (by omega),width_eq hs,Nat.add_sub_cancel,seq_run,bind_run,pair_run,pair_run]
  change outputs (t+1) b (append 1 flag (append ((t+1)*2^b*b) rows mode)) = _
  rw [outputs,flag_output,append_left (by decide : 0<1),hf,rows_out,hmo,he,
    tableParse,dite_eq_left hs]
  rfl

theorem correct (s b t : Nat) (hl : l < 2^v) (len : bs.length = n)
    (data : ∀ i < n, x i = stream bs i) (hx : Holds x n v l) :
    outputs t b ((table s b t n v).run x) = tableParse s b t (bs.take l) := by
  by_cases hs : 0<s
  · cases t with
    | zero => rw [table,ite_eq_left (Or.inr rfl),outputs,zeros_out,zeros_out,zeros_out,
        tableParse,dite_eq_left hs];rfl
    | succ t => exact success hs t b hl len data hx
  · rw [table,ite_eq_left (Or.inl (by omega)),outputs,zeros_out,zeros_out,zeros_out,tableParse,
      dite_eq_right hs]
    rfl

end Tables

theorem kernel_TableParse : HasKernel TableParse 5 := by
  intro ps hp
  match ps,hp with
  | [s,b,t,n,v],_ =>
    refine ⟨⟨table s b t n v,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,a,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : u.length = n ∧ ∀ b ∈ u, b < 2 := hx.2 _ List.mem_cons_self
    have ha : a.length = 1 ∧ ∀ b ∈ a, b < 2^v := hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp ha.1
    let x := portIn n 1 u (portIn 1 v [l] (stream cs))
    change some (Tables.outputs t b ((table s b t n v).run x)) =
      some (tableParse s b t ((natsToBits (fit n u)).take l))
    rw [Ops.fit_of_length hu.1]
    exact congrArg some (Tables.correct s b t (ha.2 l List.mem_cons_self)
      (by simp [natsToBits,hu.1]) (bitPort_at _ hu.1 hu.2) (length_input u (stream cs)))

end AdvancedCryptography.ExpLUT.Arch.NAND
