import PE.ExpLUT.Practical.PackedEval.Sweep
import PE.ExpLUT.Practical.PackedEval.Physical
import PE.ExpLUT.Practical.PackedEval.Residency

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Every nonzero digit gives one branch call. Batching belongs
to the second digit, whose inputs have the left digit as parent. -/
def calls (s : ℕ) := [(s,1)] ++ ((List.range 15).map fun i => (2+i,1)) ++
    ((List.range 15).map fun i => (17+i,16))

def visits := ((List.range 2).flatMap calls)
def leaves := (List.range 2).flatMap fun s =>
  (List.range 16).flatMap fun hi => (List.range 16).map fun lo => (s,lo+16*hi)

theorem loop_counts :
    visits.length = 62 ∧ (visits.map Prod.snd).sum=512 ∧
    (visits.filter (fun z => z.2==1)).length=32 ∧
    (visits.filter (fun z => z.2==16)).length=30 ∧
    (visits.filter (fun z => shift z.1==0)).length=2 ∧
    leaves.length=512 ∧ ((List.range 60).length=60) ∧
    ((List.range 30).length=30) := by decide +kernel

theorem call_domain (h : (p,c) ∈ visits) :
    p<32 ∧ (c=1 ∨ c=16) ∧ (p<17 ↔ c=1) ∧
    (shift p=0 ↔ p<2) ∧
    (2≤p → shift p ∈ helperList ∧ 256-shift p ∈ helperList) := by
  have hd : ∀ z ∈ visits, z.1<32 ∧ (z.2=1 ∨ z.2=16) ∧ (z.1<17 ↔ z.2=1) := by decide +kernel
  obtain ⟨hp,hc,hb⟩ := hd _ h
  exact ⟨hp,hc,hb,(shift_ok hp).1,(shift_ok hp).2.2⟩

theorem call_cases (hs : t < 2) :
    calls t = [(t,1)] ++ ((List.range 15).map fun i => (pkgAt 0 (i+1),1)) ++
    ((List.range 15).map fun i => (pkgAt 1 (i+1),16)) := by
  interval_cases t <;> decide

theorem per_row (hn : n≤14) :
    2*61+n*62 = (2+n)*60+(2+n)+n ∧
    62*(2*61+n*62) < 2^31 ∧
    512*30*((2+n)*2)<2^31 ∧ 512*(2+n)*60<2^31 := by omega

theorem switch_reads (hk : k<60) (hc : c=1 ∨ c=16) (hb : b<c) :
    let side := k%2
    let a := (side*c+b)*30+k/2
    a < c*60 ∧ a/30/c=side ∧ a/30%c=b ∧ a%30=k/2 ∧
    30+k/2<60 ∧ b*30+30≤c*30 ∧ 2*(k/2)+side=k := by
  obtain ⟨ha,hp,hc,hd⟩ := coefficient_address hc hb (show k%2<2 by omega) hk
  exact ⟨ha,hp,hc,hd,by omega,by omega,by omega⟩

theorem switch_column (K : Pub) (qs : Queries) (X : Grid) (p i b : ℕ)
    (hj : j<60) :
    let z := shift p
    let y := macs K qs (rotGrid z X) p 60
    branch K qs X p i b j =
      if z=0 then y i b j else columnSweep K qs z y b 60 i j := by
  simp only [branch,sweep_result _ _ _ _ _ _ hj]
  split <;> rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
