import ExpLUT.SwitchOrder

/-! Private-memory invariant across the complete tower loop. The lower
half accumulates transformed coefficients. The upper half remains zero.
The following sixteen scratch words hold the current forward transform. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Switch

def Row (p : Lane) (m : Bytes) (n : Nat) :=
  ∀ i < words p.L, Holds p m i (if i < n then p.output i else 0)

def Scratch (p : Lane) (m : Bytes) (j n : Nat) :=
  ∀ i < n, Holds p m (words p.L+i) ((p.tower j).forward i)

variable {p : Lane} {h : Heap} {m n : Bytes} {u : ByteMemory} {j i k : Nat}

private theorem clearAll (st : Stable h u m) (len : i+k = words p.L)
    (zeros : ∀ z < i, Holds p m z 0) :
    ∃ n, Runs p h m (unroll clearAt i k) n ∧ Stable h u n ∧ Row p n 0 := by
  induction k generalizing i m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,st,?_⟩
    intro z hz
    simpa using zeros z (by omega)
  | succ k ih =>
    obtain ⟨r,run,next,put⟩ := switch_clear (p := p) (i := i) st (by omega)
    have step : ∀ z < i+1, Holds p r z 0 := by
      intro z hz
      by_cases he : i = z
      · subst z; exact put.1
      · exact put.2 _ _ he (zeros z (by omega))
    obtain ⟨n,tail,last,row⟩ := ih next (by omega) step
    exact ⟨n,run.append tail,last,row⟩

private theorem stashAll (st : Stable h u m) (row : Row p m (16*j))
    (len : i+k = 8) (low : Scratch p m j (2*i)) (shape : p.L = 4 ∨ p.L = 7) :
    ∃ n, Walk p h u m (unroll (p.stashAt j) i k) n ∧ Stable h u n ∧
      Row p n (16*j) ∧ Scratch p n j 16 := by
  induction k generalizing i m with
  | zero =>
    have : i = 8 := by omega
    subst i
    exact ⟨m,.nil st,st,row,low⟩
  | succ k ih =>
    have eq : address (p.ptr j 188) (8*(2*i : Nat)) = depot+8*(words p.L+2*i) := by
      simp [Lane.ptr,address,ofInt,scratch,bytes,depot,words]
      rcases shape with h|h <;> omega
    have even : (words p.L+2*i)%2 = 0 := by unfold words; omega
    obtain ⟨r,s,run,next,a,b⟩ := switch_stash (p := p) (i := words p.L+2*i) st (by omega)
      even ((p.tower j).forward (2*i)) ((p.tower j).forward (2*i+1))
    have same : Row p s (16*j) := fun z hz =>
      b.2 z _ (by omega) (a.2 z _ (by omega) (row z hz))
    have step : Scratch p s j (2*(i+1)) := by
      intro z hz
      by_cases he : z = 2*i+1
      · subst z; rw [← Nat.add_assoc]; exact b.1
      apply b.2 _ _ (by omega)
      by_cases e : z = 2*i
      · subst z; exact a.1
      exact a.2 _ _ (by omega) (low z (by omega))
    obtain ⟨n,tail,last,out,all⟩ := ih next same (by omega) step
    refine ⟨n,?_,last,out,all⟩
    rw [unroll,Lane.stashAt,Lane.touch,Gate.events]
    simp only [eq,List.cons_append,List.nil_append]
    exact .next st run tail

private theorem gather (st : Stable h u m) (all : Scratch p m j 16)
    (good : (p.tower j).Good) (shape : p.L = 4 ∨ p.L = 7)
    (len : i+k = 16) : Walk p h u m (unroll (p.gatherAt j) i k) m := by
  induction k generalizing i with
  | zero => exact .nil st
  | succ k ih =>
    let z := shuffleIndex i
    have hz : z < 16 := by unfold z shuffleIndex; split_ifs <;> omega
    let a := sourceSlot z 16 p.k
    have ha : a < 16 := by
      change reverseLoop 4 _ 0 < 16
      simp only [reverseLoop]
      omega
    have eq : address (p.ptr j (31+10*z)) 0 = depot+8*(words p.L+a) := by
      have ptr : p.ptr j (31+10*z) = scratch p.L + 8*a := by
        unfold Lane.ptr
        split_ifs <;> first | omega | rw [show (31+10*z-31)/10 = z by omega]; rfl
      simp [ptr,address,ofInt,scratch,bytes,depot,words]
      rcases shape with h|h <;> omega
    have bound : (p.tower j).forward a < B := by
      have lt : (p.tower j).forward a < (p.tower j).q := (switch_bounds good).2.1 false 4 a
      have := good.2.1
      omega
    have read := switch_private_read h (by omega : words p.L+a < words p.L+16) bound (all a ha)
    rw [unroll,Lane.gatherAt,Lane.touch,Gate.events]
    simp only [Input.space,Input.base,Input.off,List.cons_append,List.nil_append]
    rw [eq]
    exact .next st read (ih (by omega))

private theorem saveAll (st : Stable h u m) (hj : j < p.L)
    (row : Row p m (16*j+i)) (len : i+k = 16) (shape : p.L = 4 ∨ p.L = 7) :
    ∃ n, Walk p h u m (unroll (p.saveAt j) i k) n ∧ Stable h u n ∧ Row p n (16*(j+1)) := by
  induction k generalizing i m with
  | zero =>
    rw [show 16*j+i = 16*(j+1) by omega] at row
    exact ⟨m,.nil st,st,row⟩
  | succ k ih =>
    have eq : address (p.ptr j 8) (8*i) = depot+8*(16*j+i) := by
      simp [Lane.ptr,address,ofInt,depot]
      rcases shape with h|h <;> omega
    have room : 16*j+i < words p.L+16 := by unfold words; omega
    obtain ⟨s,run,next,put⟩ := switch_save (p := p) st room ((p.tower j).aut i)
    have step : Row p s (16*j+(i+1)) := by
      intro z hz
      by_cases he : 16*j+i = z
      · subst z
        rw [ite_eq_left (by omega),Lane.output,ite_eq_left (by omega),
          show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega]
        exact put.1
      apply put.2 _ _ he
      simp only [show (z < 16*j+(i+1)) ↔ (z < 16*j+i) by omega]
      exact row z hz
    obtain ⟨n,tail,last,out⟩ := ih next step (by omega)
    refine ⟨n,?_,last,out⟩
    rw [unroll,Lane.saveAt,Lane.touch,Gate.events]
    simp only [eq,List.cons_append,List.nil_append]
    exact .next st run tail

private theorem towerRuns (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) (row : Row p m (16*j)) :
    ∃ n, Runs p h m (p.roundAt j) n ∧ Stable h u n ∧ Row p n (16*(j+1)) := by
  obtain ⟨s,store,ss,past,scratch⟩ :=
    stashAll (i := 0) (k := 8) st row rfl (by intro z hz; omega) ok.shape
  have read := gather (i := 0) (k := 16) ss scratch (ok.good j hj) ok.shape rfl
  obtain ⟨n,save,last,out⟩ := saveAll (i := 0) (k := 16) ss hj past rfl ok.shape
  exact ⟨n,switch_order ok data hj (store.append (read.append save)),last,out⟩

private theorem allTowers (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (row : Row p m (16*j)) (len : j+k = p.L) :
    ∃ n, Runs p h m (unroll p.roundAt j k) n ∧ Stable h u n ∧ Row p n (16*p.L) := by
  induction k generalizing j m with
  | zero =>
    have : j = p.L := by omega
    subst j
    exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ k ih =>
    obtain ⟨s,head,ss,out⟩ := towerRuns ok data st (by omega) row
    obtain ⟨n,tail,last,all⟩ := ih ss out (by omega)
    exact ⟨n,head.append tail,last,all⟩

private theorem readAll (ok : p.Ready) (row : Row p m (16*p.L)) (len : i+k = words p.L) :
    Runs p h m (unroll p.readAt i k) m := by
  induction k generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ k ih =>
    have atSlot := row i (by omega)
    have bound : p.output i < B := by
      unfold Lane.output
      split
      next h =>
        have good := ok.good (i/16) (by omega)
        have := good.2.1
        have := ((switch_bounds good).2.2 (i%16)).2
        omega
      next => decide
    have eq : (if i < 16*p.L then p.output i else 0) = p.output i := by
      unfold Lane.output; split <;> rfl
    rw [eq] at atSlot
    exact (switch_private_read h (by omega) bound atSlot).append (ih (by omega))

end Switch
open Switch

theorem switch_private {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) :
    ∃ n, Runs p h m (unroll clearAt 0 (Switch.words p.L) ++ unroll p.roundAt 0 p.L) n ∧
      Stable h u n ∧ Runs p h n (unroll p.readAt 0 (Switch.words p.L)) n := by
  obtain ⟨z,init,fresh,zeros⟩ := clearAll (p := p) (i := 0) (k := Switch.words p.L)
    st (by omega) (by intro i hi; omega)
  obtain ⟨n,run,last,out⟩ := allTowers (j := 0) (k := p.L) ok data fresh zeros (by omega)
  exact ⟨n,init.append run,last,readAll ok out (by omega)⟩

#print axioms switch_private
end ExpLUT
