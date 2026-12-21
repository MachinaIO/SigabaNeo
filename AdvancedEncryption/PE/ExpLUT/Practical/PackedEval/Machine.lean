import PE.ExpLUT.Practical.PackedEval.BranchKernel
import PE.ExpLUT.Practical.PackedEval.Decode

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Invoke the physical 2-term, non-resetting peMulSlots with sliced
operand pointers. The argument `j` here is the full row column. -/
def packedLut (X : Grid) (b s e : ℕ) (out : Grid) : Grid := fun i _ j =>
  let col := j%30
  let l := first col
  let x := fun d => X i b (j/30*30+l+d)
  let z := gadget (fill s e 256) col
  let y := fun d => ntt (digits z (l+d))
  read false (kernelWord false false false 0 2 0 0 (store false fun _ => out i 0 j)
    (store false x) (store false y)) 0

theorem packed_lut_word (X : Grid) (b s e : ℕ) (out : Grid) (u j : ℕ)
    (hm : m ∈ towers false) (hi : i<N) :
    packedLut X b s e out u 0 j m i = lutAdd X b s e out u 0 j m i := by
  rw [packedLut,dot_call _ _ _ _ _ hm hi];rfl

theorem packed_lut_link {X Y : Grid} {A B : State} (s : Fin date.depth) (e : ℕ)
    (hx : Linked X b r A) (hy : Linked Y 0 r B) :
    Linked (packedLut X b s e Y) 0 r (B + tableStep A s e) := by
  intro u hu j hj m hm i
  rw [packed_lut_word _ _ _ _ _ _ _ hm i.isLt]
  exact lut_link s e hx hy _ hu _ hj _ hm i

def machineRound (K : Pub) (qs : Queries) (X : Grid) (s : ℕ) :=
  let root := rowBranch K qs 1 (spill 1 X) s
  let parents := lowFamily K qs root
  (List.range 16).foldl (fun state hi =>
    let src := highFamily K qs parents hi
    (List.range 16).foldl (fun out lo => packedLut src lo s (lo+16*hi) out) state) blank

def machine (K : Pub) (qs : Queries) :=
  (List.range 2).foldl (machineRound K qs) (initial K qs)

def packedOutput (K : Pub) (qs : Queries) := flattenGrid (machine K qs) 1

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem round_link (hc : Selects K qs r C) (hx : Linked X 0 r A) (s : Fin date.depth) :
    Linked (machineRound K qs X s) 0 r (stepRef K C A s) := by
  have hu := row_root hc (spill_link hx (.inl rfl) (by decide)) s.isLt
  let f := contribution K C (FinitePE.multiply K C s A) s
  rw [step_eq,← radix_sum,← zero_add (∑ h : Fin 16, ∑ l : Fin 16, f (l.val+16*h.val))]
  unfold machineRound
  refine fold_link (blank_link _) (f := fun h => ∑ l : Fin 16, f (l.val+16*h)) ?_
  intro h hh Z D hz
  let root := rowBranch K qs 1 (spill 1 X) s
  exact fold_link (op := fun out l => packedLut (highFamily K qs (lowFamily K qs root) h)
    l s (l+16*h) out) (f := fun l => f (l+16*h)) hz
    (fun l hl _ _ ho => packed_lut_link s _ (family_link hc hu hl hh) ho)

theorem machine_link (hc : Selects K qs r C) :
    Linked (machine K qs) 0 r (evaluate K C date) := by
  let s : Fin date.depth := ⟨0,by decide⟩
  let t : Fin date.depth := ⟨1,by decide⟩
  rw [evaluate,show List.finRange date.depth=[s,t] by rfl,machine,show List.range 2=[0,1] by rfl]
  simp only [List.foldl_cons,List.foldl_nil]
  exact round_link hc (round_link hc (init_link hc 0) s) t

theorem machine_word (K : Pub) (qs : Queries) (r : ℕ) (hj : j<60)
    (hm : m ∈ towers false) (hi : i<N) :
    machine K qs r 0 j m i = engine K qs r 0 j m i := by
  have hc : Selects K qs r (ciphertext K (qs (r-2))) := fun _ => rfl
  have h := machine_link hc r (.inr rfl) j hj m hm ⟨i,hi⟩
  have g := engine_link hc r (.inr rfl) j hj m hm ⟨i,hi⟩
  exact h.val.symm.trans g.val

theorem packed_eq (K : Pub) (qs : Queries) : packedOutput K qs = output K qs := by
  funext a
  simp only [packedOutput,output,flattenGrid,store,Nat.mod_one]
  exact machine_word K qs _ (Nat.mod_lt _ (by decide))
    (index_tower (Nat.mod_lt _ (by decide : 0 < width false))).1 (Nat.mod_lt _ (by decide))

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
