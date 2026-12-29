import PE.ExpLUT.FFTAttempt
import PE.ExpLUT.FlatFold
import PE.ExpLUT.ShiftScan

/-!
# Compaction of the inverse FFT grid

Scan every address bit in ascending order. Two translated reads of the step
function in L select the current bit or a delayed bit. R marks the three gaps.
Only V, J and A carry address history between rounds. Their initial contents
are irrelevant because no delayed bit is selected before it is available.

Fuse the control logic and the route into one ascending cell loop. Forward
reads are ahead of the write head, so only backward reads need a snapshot.
B and Dg are scalar registers throughout this loop.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.CloseScan

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Room)
open BitPlanes (plane mask)
open FlatFold (compact sweep wire place)

variable {D : Dims} {κ r R v z a F d μ l i : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def changes := ["X","B","H","Dg","wrap","L","R","V","J","A"]

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := by simp [changes,localNames]

private theorem pos (b : String) :
    (cell b).idx.eval κ (bindVar e "c" i) = i := by
  simp [cell,Index.eval,Size.eval,bindVar]

private theorem read (b : String) :
    Stripes.get s κ (bindVar e "c" i) (cell b) = s b i := by
  rw [Stripes.get,pos]; rfl

private theorem fits {b : String} (room : Room D p e F) (hi : i < F)
    (hb : b ∈ localNames) : FitsRef D κ p (bindVar e "c" i) (cell b) := by
  unfold FitsRef
  rw [pos]
  exact ⟨hi.trans_le (room.fits hb),by decide⟩

private def Marker (s : Bank D) (w R : ℕ) :=
  ∀ j < w+R, s "L" j = if w ≤ j then 1 else 0

def hole (μ l d : ℕ) := d = μ ∨ d = μ+1 ∨ d = μ+l+2

instance (μ l d : ℕ) : Decidable (hole μ l d) := by unfold hole; infer_instance

private structure Flags (s : Bank D) (R μ l : ℕ) : Prop where
  mark : Marker s (μ+l+3) R
  zero : s "R" 0 = 0
  gaps : ∀ d < R, s "R" (1+d) = if hole μ l d then 0 else 1

private theorem Flags.keep {bs : List String} (h : Flags s R μ l) (fr : Preserves s t bs)
    (hl : "L" ∉ bs) (hr : "R" ∉ bs) : Flags t R μ l := by
  constructor
  · unfold Marker; rw [fr _ hl]; exact h.mark
  · rw [fr _ hr]; exact h.zero
  · rw [fr _ hr]; exact h.gaps

private theorem seed_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (lg : e "lgF" = R) (hc : col.eval κ e = μ) (hw : limit.eval κ e = μ+l+3)
    (fit : μ+l+3 ≤ R) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e seed s t ∧ Preserves s t ["L","R"] ∧ Flags t R μ l := by
  have hf : R < 2^R := Nat.lt_two_pow_self
  have unit : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have zero : FitsRef D κ p e (ptr "R") := local_fits (by decide)
  let a := put s "R" 0 0
  have ra : Runs D κ p e (sub (ptr "R") (ptr "U") (ptr "U")) s a := by
    have h := Runs.sub (s := s) room.k zero unit unit
    rw [sub_self] at h
    exact h
  let init := fun j (b : Bank D) => Preserves s b ["L","R"] ∧ b "R" 0 = 0 ∧
    ∀ i < j, b "L" i = 0 ∧ b "R" (1+i) = 1
  have base : init 0 a := ⟨(put_frame _ _ _ _).more (by simp),by simp [a,put],by simp⟩
  have loop : ∃ b, Runs D κ p e (.loop "c" "lgF" (.seq [
      .copy (cell "L") (ptr "R") 1, .copy (cell "R" "c" 1) (ptr "U") 1])) a b ∧ init R b := by
    refine Runs.loop_inv (I := init) lg base ?_
    rintro j hj b ⟨fr,bz,old⟩
    let c := put b "L" j 0
    have idx : (cell "R" "c" 1).idx.eval κ (bindVar e "c" j) = 1+j := by
      simp [cell,Index.eval,Size.eval,bindVar]
    have f : FitsRef D κ p (bindVar e "c" j) (cell "R" "c" 1) := by
      unfold FitsRef; rw [idx]
      exact ⟨show 1+j+1 ≤ 3 * span p by omega,by decide⟩
    have h1 := Runs.copy_one (s := b) (fits (κ := κ) (b := "L") room (hj.trans hf) (by decide))
      (local_fits (b := "R") (by decide))
    rw [Stripes.set,pos,show Stripes.get b κ (bindVar e "c" j) (ptr "R") = 0 from bz] at h1
    have h2 := Runs.copy_one (s := c) f (local_fits (b := "U") (by decide))
    have bu : c "U" 0 = 1 := by rw [show c "U" = b "U" from rfl,fr _ (by decide),hu]
    rw [Stripes.set,idx,show Stripes.get c κ (bindVar e "c" j) (ptr "U") = 1 from bu] at h2
    refine ⟨put c "R" (1+j) 1,.cons h1 (.cons h2 .nil),?_,?_,?_⟩
    · exact fr.again ((put_frame _ _ _ _).chain (put_frame _ _ _ _))
    · simp [c,put,show 0 ≠ 1+j by omega,bz]
    · intro i hi
      by_cases he : i = j
      · subst i; simp [put,c]
      · simpa [put,c,he] using old i (by omega)
  obtain ⟨b,rb,fb,bz,old⟩ := loop
  let w := μ+l+3
  let c := writeRange b "L" w R (fun j => b "R" (1+j))
  have fl : FitsRef D κ p e (ptr "L" limit) R := by
    change limit.eval κ e + 0 + R ≤ 3 * span p ∧ 0 < R
    rw [hw]; omega
  have fz : FitsRef D κ p e (ptr "R" 1) R := by
    change 1 + R ≤ 3 * span p ∧ 0 < R
    omega
  have rc : Runs D κ p e (.copy (ptr "L" limit) (ptr "R" 1) "lgF") b c := by
    simpa [c,w,ptr,Index.eval,Size.eval,hw] using Runs.copy (s := b) (sz := "lgF") lg fl fz
  have clear {u : Bank D} (uz : u "R" 0 = 0) {off : Size} {k : ℕ}
      (he : off.eval κ e = k) (hk : k ≤ R) :
      Runs D κ p e (.copy (ptr "R" off) (ptr "R") 1) u (put u "R" k 0) := by
    have f : FitsRef D κ p e (ptr "R" off) := by
      change off.eval κ e + 0 + 1 ≤ 3 * span p ∧ 0 < 1
      omega
    have h := Runs.copy_one (s := u) f zero
    rw [show Stripes.get u κ e (ptr "R") = 0 from uz,Stripes.set,
      show (ptr "R" off).idx.eval κ e = k by simp [ptr,Index.eval,he]] at h
    exact h
  let u := put c "R" (μ+1) 0
  let v := put u "R" (μ+2) 0
  let t := put v "R" w 0
  have ru := clear (u := c) bz (off := col+1) (congrArg (· + 1) hc) (by omega)
  have rv := clear (u := u) (by simp [u,c,put,writeRange,bz]) (off := col+2)
    (congrArg (· + 2) hc) (by omega)
  have rt := clear (u := v) (by simp [v,u,c,put,writeRange,bz]) hw fit
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons ru (.cons rv (.cons rt .nil))))),?_,?_,?_,?_⟩
  · intro y hy
    have eq := fb y hy
    simp at hy
    simp [t,v,u,c,put,writeRange,hy,eq]
  · intro j hj
    by_cases h : w ≤ j
    · have hj' : j < w+R := hj
      have val := (old (j-w) (by omega)).2
      simp [t,v,u,c,put,writeRange,h,hj',val,show μ+l+3 ≤ j from h]
    · simp [t,v,u,c,put,writeRange,h,(old j (by omega)).1,show ¬ μ+l+3 ≤ j from h]
  · simp [t,v,u,c,w,put,writeRange,bz]
  · intro j hj
    simp only [t,v,u,c,w,put,writeRange,Function.update_self]
    by_cases h : hole μ l j
    · rw [ite_eq_left h]
      rcases h with h|h|h <;> subst j <;> simp [Function.update_apply] <;> omega
    · rw [ite_eq_right h]
      unfold hole at h
      simp [Function.update_of_ne (show 1+j ≠ μ+l+3 by omega),
        Function.update_of_ne (show 1+j ≠ μ+2 by omega),
        Function.update_of_ne (show 1+j ≠ μ+1 by omega),(old j hj).2]

private theorem pick_run {yes no : Ref} {off : Size} {w k : ℕ}
    (fit : w+R ≤ 3 * span p)
    (mark : Marker s w R) (lt : k+d < w+R) (move : e "moveBit" = d)
    (stable : off.eval κ (bindVar e "c" i) = k)
    (hx : FitsRef D κ p (bindVar e "c" i) yes)
    (hy : FitsRef D κ p (bindVar e "c" i) no) :
    Runs D κ p (bindVar e "c" i) (pick yes no off) s (put s "Dg" 0
      (if w ≤ k+d then Stripes.get s κ (bindVar e "c" i) yes
      else Stripes.get s κ (bindVar e "c" i) no)) := by
  have idx : (flag off).idx.eval κ (bindVar e "c" i) = k+d := by
    simp [flag,cell,Index.eval,Size.eval,stable,bindVar,move]
  have f : FitsRef D κ p (bindVar e "c" i) (flag off) := by
    unfold FitsRef
    rw [idx]
    exact ⟨show k+d+1 ≤ 3 * span p by omega,by decide⟩
  have h := Runs.sel (s := s) (local_fits (b := "Dg") (by decide)) f hx hy
  have flag : Stripes.get s κ (bindVar e "c" i) (flag off) =
      if w ≤ k+d then 1 else 0 := by rw [Stripes.get,idx]; exact mark _ lt
  rw [flag] at h
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  by_cases he : w ≤ k+d <;> simpa [pick,he,Stripes.set,ptr,Index.eval] using h

private structure History (s : Bank D) (F d : ℕ) : Prop where
  first : 1 ≤ d → ∀ i < F, s "V" i = plane D (d-1) i
  second : 2 ≤ d → ∀ i < F, s "J" i = plane D (d-2) i
  third : 3 ≤ d → ∀ i < F, s "A" i = plane D (d-3) i

private theorem History.keep {bs : List String} (h : History s F d) (fr : Preserves s t bs)
    (hv : "V" ∉ bs) (hj : "J" ∉ bs) (ha : "A" ∉ bs) : History t F d := by
  constructor
  · rw [fr _ hv]; exact h.first
  · rw [fr _ hj]; exact h.second
  · rw [fr _ ha]; exact h.third

private theorem delay_run (room : Room D p e F) (hf : 0 < F) (hist : History s F d)
    (dir : Has (s "H") 0 F (plane D d)) :
    ∃ t, Runs D κ p e delay s t ∧ Preserves s t ["A","J","V"] ∧ History t F (d+1) := by
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) F := by
    change 0 + F ≤ cap D p b ∧ _
    rw [Nat.zero_add]
    exact ⟨room.fits hb,hf⟩
  let u := writeRange s "A" 0 F (s "J")
  let y := writeRange u "J" 0 F (u "V")
  let t := writeRange y "V" 0 F (y "H")
  have cp (a : Bank D) (b c : String) (hb : b ∈ localNames) (hc : c ∈ localNames) :
      Runs D κ p e (.copy (ptr b) (ptr c) "F") a (writeRange a b 0 F (a c)) := by
    simpa [ptr,Index.eval] using Runs.copy (s := a) (sz := "F") room.f (fit b hb) (fit c hc)
  refine ⟨t,.cons (cp s "A" "J" (by decide) (by decide))
    (.cons (cp u "J" "V" (by decide) (by decide))
    (.cons (cp y "V" "H" (by decide) (by decide)) .nil)),?_,?_,?_,?_⟩
  · intro b hb
    simp at hb
    simp [t,y,u,writeRange,hb]
  · intro _ i hi
    simpa [t,y,u,writeRange,hi] using dir i hi
  · intro hd i hi
    simpa [t,y,u,writeRange,hi] using hist.first (by omega) i hi
  · intro hd i hi
    simpa [t,y,u,writeRange,hi] using hist.second (by omega) i hi

private theorem choose_run (room : Room D p e (2^R)) (fit : μ+l+3+R ≤ 3 * span p)
    (move : e "moveBit" = d) (size : e "split" + 2 = l) (hd : d < R) (hi : i < 2^R)
    (flags : Flags s R μ l) (hist : History s (2^R) d) (dir : s "H" i = plane D d i) :
    ∃ t, Runs D κ p (bindVar e "c" i) choose s t ∧ Preserves s t ["B","Dg"] ∧
      t "Dg" 0 = mask D (wire μ l d) i := by
  have reg (b : String) (hb : b ∈ localNames) : FitsRef D κ p (bindVar e "c" i) (ptr b) :=
    local_fits hb
  let w := μ+l+3
  let u := if w ≤ 0+d then s "A" i else s "J" i
  let b := put s "Dg" 0 u
  let v := if w ≤ l+3+d then u else s "H" i
  let c := put b "Dg" 0 v
  let t := put c "Dg" 0 (if s "R" (1+d) = 0 then s "R" 0 else v)
  have rb := pick_run (off := 0) (k := 0) fit flags.mark (by omega) move rfl
    (fits (κ := κ) (b := "A") room hi (by decide)) (fits (b := "J") room hi (by decide))
  rw [read,read] at rb
  have rc := pick_run (s := b) (off := beta+3) (k := l+3) fit flags.mark
    (by omega) move (congrArg (· + 3) size) (reg "Dg" (by decide))
    (fits (b := "H") room hi (by decide))
  rw [read] at rc
  have idx : keep.idx.eval κ (bindVar e "c" i) = 1+d := by
    simp [keep,cell,Index.eval,Size.eval,bindVar,move]
  have fk : FitsRef D κ p (bindVar e "c" i) keep := by
    unfold FitsRef; rw [idx]
    exact ⟨show 1+d+1 ≤ 3 * span p by omega,by decide⟩
  have rt := Runs.sel (s := c) (reg "Dg" (by decide)) fk (reg "Dg" (by decide)) (reg "R" (by decide))
  rw [show Stripes.get c κ (bindVar e "c" i) keep = s "R" (1+d) by rw [Stripes.get,idx]; rfl] at rt
  refine ⟨t,.cons rb (.cons rc (.cons rt .nil)),?_,?_⟩
  · intro y hy
    simp at hy
    simp [t,c,b,put,hy]
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  simp only [t,put,Function.update_self,u,v,w,dir,flags.zero,flags.gaps d hd]
  by_cases h : hole μ l d
  · have eq : wire μ l d i = false := by
      unfold hole at h
      unfold wire
      split_ifs <;> first | rfl | omega
    simp [mask,h,eq]
  rw [ite_eq_right h,ite_eq_right one_ne_zero]
  unfold hole at h
  by_cases h₁ : d < μ
  · rw [ite_eq_right (by omega)]
    simp [wire,mask,plane,h₁]
  rw [ite_eq_left (by omega)]
  have h₂ : ¬ d < μ+2 := by omega
  by_cases h₃ : d < μ+2+l
  · rw [ite_eq_right (by omega),hist.second (by omega) i hi]
    simp [wire,mask,plane,h₁,h₂,h₃]
  · rw [ite_eq_left (by omega),hist.third (by omega) i hi]
    simp [wire,mask,plane,h₁,h₂,h₃,show d ≠ μ+2+l by omega]

/-- A round below μ is an identity on the live window. Starting at μ it
appends exactly one compact instruction, including all three padding bits. -/
def state (F μ l : ℕ) (x : Mem D) (d : ℕ) := sweep F (compact μ l (d-μ)) x

theorem transition (x : Mem D) (i : ℕ) (hi : i < F) :
    state F μ l x (d+1) i =
      BitStage.stage .route d (place μ l d).mask (state F μ l x d) i := by
  by_cases hd : d < μ
  · simp [state,show d+1-μ = 0 by omega,show d-μ = 0 by omega,BitStage.stage_route,
      place,wire,hd]
  · have eq : compact μ l (d+1-μ) =
        compact μ l (d-μ) ++ [⟨.route,d,(place μ l d).mask⟩] := by
      simp only [compact,show d+1-μ = d-μ+1 by omega,List.range_succ,List.map_append,
        List.map_singleton,show μ+(d-μ) = d by omega]
    rw [state,eq,FlatFold.sweep_append,sweep,List.foldl_cons,List.foldl_nil,CoeffFFT.tab_at _ _ hi]
    rfl

/-- Comparing the two bits needs only a subtraction followed by a zero test.
The unselected stream can contain any word in its allocated window. -/
private theorem route_at (hd : d < R) (hi : i < 2^R)
    (hx : ∀ j, i ≤ j → j < 2^R → s "X" j = x j)
    (back : ∀ j < 2^R, s "wrap" (2^d+j) = x j) :
    (if mask D (wire μ l d) i - plane D d i = 0 then s "X" i
     else if plane D d i = 0 then s "X" (2^d+i) else s "wrap" i) =
      BitStage.stage .route d (place μ l d).mask x i := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  have hj := BitStage.flip_lt hd hi
  rw [hx i le_rfl hi,BitStage.stage_route]
  cases h : i.testBit d with
  | false =>
    rw [BitStage.flip_up h,add_comm i] at hj ⊢
    rw [hx _ (Nat.le_add_left _ _) hj]
    cases g : wire μ l d i <;> simp [place,plane,mask,h,g]
  | true =>
    have eq := back _ hj
    rw [BitStage.flip_down h] at eq
    rw [eq]
    cases g : wire μ l d i <;> simp [place,plane,mask,h,g]

private theorem lane_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (move : e "moveBit" = d) (size : e "split" + 2 = l) (hd : d < R)
    (hw : μ+l+3 ≤ R) (hi : i < 2^R) (flags : Flags s R μ l)
    (hist : History s (2^R) d) (dir : s "H" i = plane D d i)
    (hx : ∀ j, i ≤ j → j < 2^R → s "X" j = x j)
    (back : ∀ j < 2^R, s "wrap" (2^d+j) = x j) :
    ∃ t, Runs D κ p (bindVar e "c" i) lane s t ∧ Preserves s t ["B","Dg","X"] ∧
      t "X" = Function.update (s "X") i (BitStage.stage .route d (place μ l d).mask x i) := by
  have hf : R < 2^R := Nat.lt_two_pow_self
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  obtain ⟨a,ra,fa,va⟩ := choose_run (κ := κ) room (by omega) move size hd
    hi flags hist dir
  let env := bindVar e "c" i
  have dg : FitsRef D κ p env (ptr "Dg") := local_fits (by decide)
  have b : FitsRef D κ p env (ptr "B") := local_fits (by decide)
  have h := fits (κ := κ) (b := "H") room hi (by decide)
  have f := fits (κ := κ) (b := "X") room hi (by decide)
  have g := fits (κ := κ) (b := "wrap") room hi (by decide)
  have idx : ahead.idx.eval κ env = 2^d+i := by
    simp [ahead,cell,Index.eval,Size.eval,env,bindVar,BitStage.offset,move]
  have ft : FitsRef D κ p env ahead := by
    unfold FitsRef
    rw [idx]
    exact ⟨show 2^d+i+1 ≤ 3 * span p by omega,by decide⟩
  let diff := a "Dg" 0 - a "H" i
  let u := put a "Dg" 0 diff
  let other := if u "H" i = 0 then u "X" (2^d+i) else u "wrap" i
  let v := put u "B" 0 other
  have ru := Runs.sub (s := a) (room.bind "c" i).k dg dg h
  rw [read] at ru
  have rv := Runs.sel (s := u) b h g ft
  have eq : Stripes.get u κ env ahead = u "X" (2^d+i) := by rw [Stripes.get,idx]; rfl
  rw [read,read,eq] at rv
  have rt := Runs.sel (s := v) f dg b f
  rw [read,Stripes.set,pos] at rt
  let t := put v "X" i (if v "Dg" 0 = 0 then v "X" i else v "B" 0)
  refine ⟨t,.cons ra (.cons ru (.cons rv (.cons rt .nil))),?_,?_⟩
  · intro y hy
    simp at hy
    simp [t,v,u,put,hy,fa y (by simp [hy])]
  · rw [← route_at hd hi hx back]
    simp [t,v,u,put,diff,other,va,fa "H" (by decide),fa "X" (by decide),
      fa "wrap" (by decide),dir]

private theorem route_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (move : e "moveBit" = d) (size : e "split" + 2 = l) (hd : d < R)
    (hw : μ+l+3 ≤ R) (flags : Flags s R μ l) (hist : History s (2^R) d)
    (dir : Has (s "H") 0 (2^R) (plane D d)) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e route s t ∧ Preserves s t ["wrap","B","Dg","X"] ∧
      Has (t "X") 0 (2^R) (BitStage.stage .route d (place μ l d).mask x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have fx : FitsRef D κ p e (ptr "X") (2^R) :=
    ⟨by change 0 + 2^R ≤ 3 * span p; omega,Nat.two_pow_pos _⟩
  have fb : FitsRef D κ p e (ptr "wrap" BitStage.offset) (2^R) := by
    refine ⟨?_,Nat.two_pow_pos _⟩
    change 2^(e "moveBit") + 0 + 2^R ≤ 3 * span p
    rw [move]
    omega
  let a := writeRange s "wrap" (2^d) (2^R) (s "X")
  have ra : Runs D κ p e (.copy (ptr "wrap" BitStage.offset) (ptr "X") "F") s a := by
    simpa [a,ptr,Index.eval,Size.eval,BitStage.offset,move] using
      Runs.copy (s := s) (sz := "F") room.f fb fx
  have fa : Preserves s a ["wrap"] := fun _ hn => Function.update_of_ne (by simpa using hn) _ _
  simp only [Has,zero_add] at dir input
  have back : ∀ j < 2^R, a "wrap" (2^d+j) = x j := by
    intro j hj
    simp [a,writeRange,hj,input j hj]
  let y := BitStage.stage .route d (place μ l d).mask x
  let inv := fun i (t : Bank D) => Preserves a t ["B","Dg","X"] ∧
    ∀ j, t "X" j = if j < i then y j else s "X" j
  have init : inv 0 a := ⟨fun _ _ => rfl,by simp [fa "X" (by decide)]⟩
  suffices loop : ∃ t, Runs D κ p e (.loop "c" "F" lane) a t ∧ inv (2^R) t by
    obtain ⟨t,rt,ft,out⟩ := loop
    refine ⟨t,.cons ra (.cons rt .nil),fa.chain ft,?_,?_⟩
    · intro i hi; rw [zero_add,out,ite_eq_left hi]
    · intro i hi; rw [out,ite_eq_right hi.not_gt]
  refine Runs.loop_inv (I := inv) room.f init ?_
  rintro i hi u ⟨fu,cur⟩
  have fr := fa.chain fu
  have future : ∀ j, i ≤ j → j < 2^R → u "X" j = x j := by
    intro j hj ht
    rw [cur,ite_eq_right hj.not_gt,input j ht]
  obtain ⟨t,rt,ft,out⟩ := lane_run (κ := κ) room alloc move size hd hw hi
    (flags.keep fr (by decide) (by decide)) (hist.keep fr (by decide) (by decide) (by decide))
    (by rw [fr _ (by decide),dir i hi]) future (by rw [fu _ (by decide)]; exact back)
  refine ⟨t,rt,fu.again ft,?_⟩
  intro j
  rw [out]
  by_cases hj : j = i
  · subst j; simp [y]
  · simp only [Function.update_of_ne hj,cur,show j < i+1 ↔ j < i by omega]

private def modified := ["X","B","H","Dg","wrap","V","J","A"]

private theorem round_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (move : e "moveBit" = d) (size : e "split" + 2 = l)
    (hd : d < R) (hw : μ+l+3 ≤ R) (hu : s "U" 0 = 1)
    (flags : Flags s R μ l) (hist : History s (2^R) d)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e round s t ∧ Preserves s t modified ∧ History t (2^R) (d+1) ∧
      Has (t "X") 0 (2^R) (BitStage.stage .route d (place μ l d).mask x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have len : Size.eval κ e "F" = 2^R := room.f
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (bit := "moveBit") (d := d)
    room.k hu len small (room.fits (by decide)) (by decide) (by decide) (fun _ _ => move)
  obtain ⟨b,rb,fb,out,tail⟩ := route_run (κ := κ) (x := x) room alloc move size hd hw
    (flags.keep ha.frame (by decide) (by decide))
    (hist.keep ha.frame (by decide) (by decide) (by decide)) ha.data
    (by rw [ha.frame _ (by decide)]; exact input)
  have fr := ha.frame.chain fb
  obtain ⟨t,rt,ft,ht⟩ := delay_run (κ := κ) room (Nat.two_pow_pos R)
    (hist.keep fr (by decide) (by decide) (by decide)) (by rw [fb _ (by decide)]; exact ha.data)
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),(fr.chain ft).more (by simp [modified]),ht,?_,?_⟩
  · rw [ft _ (by decide)]; exact out
  · intro i hi
    rw [ft _ (by decide),tail _ hi,ha.frame _ (by decide)]

private structure Progress (s t : Bank D) (R μ l : ℕ) (x : Mem D) (d : ℕ) : Prop where
  frame : Preserves s t changes
  flags : Flags t R μ l
  hist : History t (2^R) d
  data : Has (t "X") 0 (2^R) (state (2^R) μ l x d)
  tail : ∀ i, 2^R ≤ i → t "X" i = s "X" i

/-- A closed scan with only the bindings needed by this component. -/
theorem run_window (room : Room D p e (2^R)) (alloc : 2^R ≤ span p) (small : 2^R < D.q)
    (lg : e "lgF" = R) (size : e "split" + 2 = l) (cols : l + e "parity" = μ)
    (hw : μ+l+3 ≤ R) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) (compact μ l (R-μ)) x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have hc : col.eval κ e = μ := by simp [col,beta,Size.eval,size,cols]
  have eval : limit.eval κ e = μ+l+3 := by simp [limit,hc,beta,Size.eval,size]
  obtain ⟨a,ra,fa,flags⟩ := seed_run room alloc lg hc eval hw hu
  have init : Progress s a R μ l x 0 := by
    refine ⟨fa.more (by simp [changes]),flags,⟨by simp,by simp,by simp⟩,?_,?_⟩
    · rw [fa _ (by decide)]
      simpa [state,compact,sweep] using input
    · intro i _
      rw [fa _ (by decide)]
  suffices loop : ∃ t, Runs D κ p e (.loop "moveBit" "lgF" round) a t ∧
      Progress s t R μ l x R by
    obtain ⟨t,rt,h⟩ := loop
    exact ⟨t,.cons ra (.cons rt .nil),h.frame,h.data,h.tail⟩
  refine Runs.loop_inv (I := fun d t => Progress s t R μ l x d) lg init ?_
  intro d hd b hb
  have unit : b "U" 0 = 1 := by rw [hb.frame _ (by decide),hu]
  obtain ⟨t,rt,ft,ht,out,tail⟩ := round_run (κ := κ) (room.bind "moveBit" d) alloc small
    (by simp [bindVar]) size hd hw unit hb.flags hb.hist hb.data
  refine ⟨t,rt,hb.frame.again (ft.more (by simp [modified,changes])),
    hb.flags.keep ft (by decide) (by decide),ht,?_,?_⟩
  · intro i hi
    rw [out i hi,transition x i hi]
  · intro i hi
    rw [tail i hi,hb.tail i hi]

theorem runs (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) (compact (z+2+a) (z+2) (R-(z+2+a))) x) := by
  have hw : z+2+a+(z+2)+3 ≤ R := by
    have := hc.ltz
    have := hc.lta
    have := h.spare
    omega
  obtain ⟨t,rt,ft,out,_⟩ := run_window (κ := κ) h.toRoom alloc h.space h.address
    (by rw [hc.index]) (by rw [hc.parity]) hw hu input
  exact ⟨t,rt,ft,out⟩

/-- Connect to the inverse fold without assuming anything about the number
of parents. Only the active prefix is interpreted as decoded coefficients. -/
theorem runs_packed (h : Sweep.Bounds D p e r R v) (hc : Sweep.Choice e v z a)
    (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1) (g : FlatTree.Shape)
    (he : g.e = Sweep.degree z a)
    (input : Has (s "X") 0 (2^R) (FlatFold.folded D R g x)) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.packed D R g x) ∧
      ∀ L, 8*g.cells ≤ 2^R → g.cells ≤ L →
        Has (t "X") 0 g.cells (FlatTree.Grid.decode D L g x) := by
  have ha := hc.lta
  have hz := hc.ltz
  have spare := h.spare
  unfold Sweep.degree at he
  have hr : g.e+3 ≤ R := by omega
  have hl : g.p.l = z+2 := by change g.e/2 = z+2; omega
  have hm : FlatFold.mu g = z+2+a := by unfold FlatFold.mu; omega
  obtain ⟨t,rt,ft,ht⟩ := runs (κ := κ) h hc alloc hu input
  have out : Has (t "X") 0 (2^R) (FlatFold.packed D R g x) := by
    rw [FlatFold.packed,hm,hl]
    exact ht
  refine ⟨t,rt,ft,out,?_⟩
  intro L hf hL i hi
  rw [out i (by omega),FlatFold.packed_at D hr hf hL x hi]

/-! ## Standalone circuit on the shared arena -/
namespace Cost

def program (S z a : ℕ) : Implementation where
  name := "Inverse grid compaction"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S),
    ("split",.const z),("parity",.const a)]
  buffers := ("U" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"Close",["X","U"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S z a : ℕ) : (program S z a).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem program_runs {S κ : ℕ} (hz : z < Sweep.splits S κ) (ha : a < 2)
    {s : Bank (dims S κ)} {x : Mem (dims S κ)} (hu : s "U" 0 = 1)
    (input : Has (s "X") 0 (Sweep.L S κ) x) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S z a).sizeEnv κ) node s t ∧
      Preserves s t changes ∧ Has (t "X") 0 (Sweep.L S κ)
        (sweep (Sweep.L S κ) (compact (z+2+a) (z+2) (Sweep.R S κ-(z+2+a))) x) ∧
      ∀ i, Sweep.L S κ ≤ i → t "X" i = s "X" i := by
  have hf : 2^Sweep.R S κ ≤ span (Sweep.arena S κ) := (Sweep.span_arena S κ).symm.le
  have hw : z+2+a+(z+2)+3 ≤ Sweep.R S κ := by have := Sweep.candidate S κ hz ha; omega
  exact run_window ⟨rfl,rfl,by omega⟩ hf (Sweep.fits_q S κ) rfl rfl rfl hw hu input

private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

/-- Three affine marker reads and two nonlinear offsets are charged by
the outer loop. Each cell does five selects, one subtraction and nine
unit-stride head moves, counting repeated references separately. -/
def perBit (F K R : Size) :=
  let sel := K+K+K+K
  let choose := sel+(sel+sel)
  let sub := K+(K+K+K)
  let lane := choose + (sub + (sel + sel))
  let route := F*K + F*(lane + moves K 9)
  let save := F*K+(F*K+F*K)
  let body := BitPlanes.Cost.expanded K F R + (route + save)
  let full := (3*F)*K
  body + (1 + full + 2*K + 2*K + 2*K + full)

def initial (K R : Size) :=
  (K+(K+K+K)) + (R*((K+K)+moves K 2) + (R*K + (K+(K+K))))

def expanded (F K R : Size) :=
  initial K R + R * perBit F K R

theorem work_expanded (S z a : ℕ) :
    node.work (program S z a) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

/-- The checker can classify the full work expression, including the
nonlinear movement charges. Use the same kernel reduction as for validity. -/
theorem reported_order (S z a : ℕ) : (node.work (program S z a)).order = some ⟨3,4⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

private theorem perBit_eval (F K R : Size) (κ : ℕ) :
    (perBit F K R).evalK κ =
      10*K.evalK κ + 1 + F.evalK κ * (61*K.evalK κ + 3 + 2*R.evalK κ) := by
  simp only [perBit,Size.evalK,Size.eval,moves,BitPlanes.Cost.expanded]
  ring

theorem exact_work (S z a κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S z a)).evalK κ =
      (7*K+R*(7*K+1)) + R*(10*K+1+F*(61*K+3+2*R)) := by
  have eval (F K R : Size) : (expanded F K R).evalK κ =
      (initial K R).evalK κ + R.evalK κ * (perBit F K R).evalK κ := rfl
  have init (K R : Size) : (initial K R).evalK κ =
      7*K.evalK κ + R.evalK κ * (7*K.evalK κ+1) := by
    simp only [initial,Size.evalK,Size.eval,moves]
    ring
  rw [work_expanded,eval,perBit_eval,init]
  rfl

theorem work_budget (S z a κ : ℕ) :
    (node.work (program S z a)).evalK κ ≤ (ShiftScan.Cost.budget S).evalK κ := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have hf : 1 ≤ F := Nat.two_pow_pos _
  have hr : R < F := Nat.lt_two_pow_self
  have start : 7*K+R*(7*K+1) ≤ F*(16*K) := by
    have := Nat.mul_le_mul_right (7*K+1) (show R+1 ≤ F from hr)
    rw [Nat.succ_mul] at this
    exact (show 7*K+R*(7*K+1) ≤ F*(7*K+1) by omega).trans (Nat.mul_le_mul_left F (by omega))
  have outer := Nat.mul_le_mul_right (10*K+1) hf
  have inner := Nat.mul_le_mul_left F (show 10*K+1+(61*K+3+2*R) ≤ 140*K by omega)
  have per : 10*K+1+F*(61*K+3+2*R) ≤ F*(140*K) := by
    rw [Nat.mul_add] at inner
    omega
  change (7*K+R*(7*K+1)) + R*(10*K+1+F*(61*K+3+2*R)) ≤ (16+140*R)*F*K
  exact (Nat.add_le_add start (Nat.mul_le_mul_left R per)).trans_eq (by ring)

theorem work_order (S : ℕ) (split parity : ℕ → ℕ) :
    IsTheta (fun κ => (node.work (program S (split κ) (parity κ))).evalK κ) ⟨3,4⟩ := by
  apply (Size.order_sound (reported_order S 0 0)).congr
  intro κ
  rw [work_expanded,work_expanded]

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.CloseScan
