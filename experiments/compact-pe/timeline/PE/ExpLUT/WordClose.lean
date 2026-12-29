import PE.ExpLUT.CloseScan

/-!
# Inverse grid compaction from two word parameters

A single increasing pass builds both step tables and the keep bits.
The step tables start at F. L rises at μ+2 and R at μ+l+3. Comparing
L at offsets d and d+2 detects the two column gaps. The second counter
hits zero at the row gap. The low R words of bank R store the keep bits.
The physical scan uses only public offsets, including in its inner loop.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordClose

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid
open Sweep (Room Bounds)
open BitPlanes (plane mask)
open FlatFold (compact sweep wire place)
open CloseScan (ahead delay state transition hole)

variable {D : Dims} {κ r R v F d μ l i : ℕ} {p : Plan} {e : Env}
  {s t : Bank D} {x : Mem D}

def changes := CloseScan.changes

theorem local_changes : ∀ b ∈ changes, b ∈ localNames := CloseScan.local_changes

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

private theorem mark_ref {z : String} {n : ℕ} (room : Room D p e (2^R))
    (alloc : 2^R ≤ span p) (move : e "moveBit" = d) (hz : z ∈ localNames)
    (hd : d < R) (hn : n ≤ 2) :
    FitsRef D κ p e (mark z n) ∧ (mark z n).idx.eval κ e = 2^R+(d+n) := by
  have idx : (mark z n).idx.eval κ e = 2^R+(d+n) := by
    simp [mark,cell,Index.eval,Size.eval,room.f,move]; omega
  refine ⟨?_,idx⟩
  have : R < 2^R := Nat.lt_two_pow_self
  unfold FitsRef
  rw [idx]
  change 2^R+(d+n)+1 ≤ cap D p z ∧ 0 < 1
  rw [cap_local hz]
  omega

private theorem keep_ref (room : Room D p e (2^R)) (move : e "moveBit" = d) (hd : d < R) :
    FitsRef D κ p e keep ∧ keep.idx.eval κ e = d := by
  have idx : keep.idx.eval κ e = d := by simp [keep,cell,Index.eval,Size.eval,move]
  refine ⟨?_,idx⟩
  unfold FitsRef
  rw [idx]
  exact ⟨(hd.trans Nat.lt_two_pow_self).trans_le (room.fits (by decide)),by decide⟩

private structure Flags (s : Bank D) (R μ l d : ℕ) : Prop where
  lo : ∀ j ≤ d+1, s "L" (2^R+j) = if μ+2 ≤ j then 1 else 0
  hi : ∀ j ≤ d, s "R" (2^R+j) = if μ+l+3 ≤ j then 1 else 0
  live : ∀ j < d, s "R" j = if hole μ l j then 0 else 1

private theorem Flags.keep {bs : List String} (h : Flags s R μ l d) (fr : Preserves s t bs)
    (hl : "L" ∉ bs) (hr : "R" ∉ bs) : Flags t R μ l d := by
  constructor
  · rw [fr _ hl]; exact h.lo
  · rw [fr _ hr]; exact h.hi
  · rw [fr _ hr]; exact h.live

private def scratch := ["L","R","B","Dg","H"]

private structure Counter (s t : Bank D) (R μ l d : ℕ) : Prop where
  frame : Preserves s t scratch
  flags : Flags t R μ l d
  col : t "B" 0 = (↑μ : ZMod D.q) - ↑d
  row : t "Dg" 0 = (↑(μ+l+2 : ℕ) : ZMod D.q) - ↑d

/-- Both counters may wrap after hitting zero. Neither can hit zero twice. -/
private theorem test {n : ℕ} (small : 2^R < D.q) (hn : n < R) (hd : d < R) :
    (↑n : ZMod D.q) - ↑d = 0 ↔ n = d := by
  have hr : R < D.q := Nat.lt_two_pow_self.trans small
  rw [sub_eq_zero]
  refine ⟨fun eq => ?_,fun eq => congrArg _ eq⟩
  have := congrArg ZMod.val eq
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hn.trans hr),
    Nat.mod_eq_of_lt (hd.trans hr)] at this

set_option maxHeartbeats 800000 in
private theorem tick_run (h : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q)
    (move : e "moveBit" = d) (hd : d < R) (hw : μ+l+3 ≤ R)
    (hu : s "U" 0 = 1) (prev : Counter s t R μ l d) :
    ∃ u, Runs D κ p e tick t u ∧ Counter s u R μ l (d+1) := by
  have unit : t "U" 0 = 1 := by rw [prev.frame _ (by decide),hu]
  have b : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have dg : FitsRef D κ p e (ptr "Dg") := local_fits (by decide)
  have hh : FitsRef D κ p e (ptr "H") := local_fits (by decide)
  have un : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have hf : R < 2^R := Nat.lt_two_pow_self
  have fz : FitsRef D κ p e zero := by
    change e "F"+0+1 ≤ 3*span p ∧ 0 < 1
    rw [h.f]; omega
  have atMark (z : String) (hz : z ∈ localNames) (n : ℕ) (hn : n ≤ 2) :=
    mark_ref (κ := κ) (n := n) h alloc move hz hd hn
  obtain ⟨fl,il⟩ := atMark "L" (by decide) 0 (by decide)
  obtain ⟨fl₁,il₁⟩ := atMark "L" (by decide) 1 (by decide)
  obtain ⟨fl₂,il₂⟩ := atMark "L" (by decide) 2 (by decide)
  obtain ⟨fr,component⟩ := atMark "R" (by decide) 0 (by decide)
  obtain ⟨fr₁,component₁⟩ := atMark "R" (by decide) 1 (by decide)
  obtain ⟨fk,ik⟩ := keep_ref (κ := κ) h move hd
  have col : t "B" 0 = 0 ↔ μ = d := by rw [prev.col]; exact test small (by omega) hd
  have row : t "Dg" 0 = 0 ↔ μ+l+2 = d := by rw [prev.row]; exact test small (by omega) hd
  let a := put t "L" (2^R+(d+2)) (if μ+2 ≤ d+2 then 1 else 0)
  have ra : Runs D κ p e (.select (mark "L" 2) (ptr "B") (mark "L" 1) (ptr "U")) t a := by
    have r := Runs.sel (s := t) fl₂ b fl₁ un
    have val : Stripes.get t κ e (mark "L" 1) = if μ+2 ≤ d+1 then 1 else 0 := by
      rw [Stripes.get,il₁]; exact prev.flags.lo _ le_rfl
    rw [Stripes.set,il₂,val,show Stripes.get t κ e (ptr "U") = 1 from unit,
      show Stripes.get t κ e (ptr "B") = t "B" 0 from rfl,if_congr col rfl rfl] at r
    have eq : (if μ = d then 1 else if μ+2 ≤ d+1 then 1 else 0 : ZMod D.q) =
        if μ+2 ≤ d+2 then 1 else 0 := by split_ifs <;> first | rfl | omega
    rw [eq] at r
    exact r
  let c := put a "R" (2^R+(d+1)) (if μ+l+3 ≤ d+1 then 1 else 0)
  have rc : Runs D κ p e (.select (mark "R" 1) (ptr "Dg") (mark "R") (ptr "U")) a c := by
    have r := Runs.sel (s := a) fr₁ dg fr un
    have val : Stripes.get a κ e (mark "R") = if μ+l+3 ≤ d then 1 else 0 := by
      rw [Stripes.get,component]; exact prev.flags.hi _ le_rfl
    rw [Stripes.set,component₁,val,show Stripes.get a κ e (ptr "U") = 1 from unit,
      show Stripes.get a κ e (ptr "Dg") = t "Dg" 0 from rfl,if_congr row rfl rfl] at r
    have eq : (if μ+l+2 = d then 1 else if μ+l+3 ≤ d then 1 else 0 : ZMod D.q) =
        if μ+l+3 ≤ d+1 then 1 else 0 := by split_ifs <;> first | rfl | omega
    rw [eq] at r
    exact r
  let v : ZMod D.q := if μ+2 ≤ d+2 then (if μ+2 ≤ d then 1 else 0) else 1
  let y := put c "H" 0 v
  have ry : Runs D κ p e (.select (ptr "H") (mark "L" 2) (mark "L") (ptr "U")) c y := by
    have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
    have r := Runs.sel (s := c) hh fl₂ fl un
    have val : Stripes.get c κ e (mark "L") = if μ+2 ≤ d then 1 else 0 := by
      rw [Stripes.get,il]
      change a "L" (2^R+d) = _
      simp [a,put,prev.flags.lo d (by omega)]
    have next : Stripes.get c κ e (mark "L" 2) = if μ+2 ≤ d+2 then 1 else 0 := by
      rw [Stripes.get,il₂]
      change a "L" (2^R+(d+2)) = _
      simp [a,put]
    rw [val,next,show Stripes.get c κ e (ptr "U") = 1 from unit] at r
    by_cases he : μ+2 ≤ d+2 <;> simpa [v,y,he,Stripes.set,ptr,Index.eval] using r
  let w := put y "R" d (if hole μ l d then 0 else 1)
  have rw' : Runs D κ p e (.select keep (ptr "Dg") (ptr "H") zero) y w := by
    have r := Runs.sel (s := y) fk dg hh fz
    have val : Stripes.get y κ e zero = 0 := by
      change a "L" (e "F"+0) = 0
      rw [h.f]
      simpa [a,put] using prev.flags.lo 0 (by omega)
    have vh : Stripes.get y κ e (ptr "H") = v := by change y "H" 0 = v; simp [y,put]
    rw [val,vh,Stripes.set,ik,
      show Stripes.get y κ e (ptr "Dg") = t "Dg" 0 from rfl,if_congr row rfl rfl] at r
    have eq : (if μ+l+2 = d then 0 else v) = if hole μ l d then 0 else 1 := by
      unfold v hole
      split_ifs <;> first | rfl | omega
    rw [eq] at r
    exact r
  let z := put w "B" 0 (t "B" 0 - 1)
  let u := put z "Dg" 0 (t "Dg" 0 - 1)
  have rz : Runs D κ p e (sub (ptr "B") (ptr "B") (ptr "U")) w z := by
    have r := Runs.sub (s := w) h.k b b un
    rw [show Stripes.get w κ e (ptr "U") = 1 from unit] at r
    exact r
  have ru : Runs D κ p e (sub (ptr "Dg") (ptr "Dg") (ptr "U")) z u := by
    have r := Runs.sub (s := z) h.k dg dg un
    rw [show Stripes.get z κ e (ptr "U") = 1 from unit] at r
    exact r
  refine ⟨u,.cons ra (.cons rc (.cons ry (.cons rw' (.cons rz (.cons ru .nil))))),
    prev.frame.again ?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro j hj
    simp [scratch] at hj
    simp [u,z,w,y,c,a,put,hj]
  · intro j hj
    change a "L" (2^R+j) = _
    by_cases he : j = d+2
    · subst j; simp [a,put]
    · simp [a,put,he,prev.flags.lo j (by omega)]
  · intro j hj
    change w "R" (2^R+j) = _
    have ne : 2^R+j ≠ d := by omega
    by_cases he : j = d+1
    · subst j; simp [w,y,c,put,ne]
    · simp [w,y,c,a,put,ne,he,prev.flags.hi j (by omega)]
  · intro j hj
    change w "R" j = _
    by_cases he : j = d
    · subst j; simp [w,put]
    · simp [w,y,c,a,put,he,show j ≠ 2^R+(d+1) by omega,prev.flags.live j (by omega)]
  · simp [u,z,put,prev.col,sub_sub]
  · simp [u,put,prev.row,sub_sub]

private theorem seed_run (h : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (lg : e "lgF" = R)
    (hw : μ+l+3 ≤ R) (hu : s "U" 0 = 1) (hc : s "mid" 0 = ↑μ) (hr : s "period" 0 = ↑l) :
    ∃ t, Runs D κ p e seed s t ∧ Preserves s t scratch ∧ Flags t R μ l R := by
  have un : FitsRef D κ p e (ptr "U") := local_fits (by decide)
  have b : FitsRef D κ p e (ptr "B") := local_fits (by decide)
  have dg : FitsRef D κ p e (ptr "Dg") := local_fits (by decide)
  have mid : FitsRef D κ p e (ptr "mid") := local_fits (by decide)
  have per : FitsRef D κ p e (ptr "period") := local_fits (by decide)
  have hf := Nat.two_pow_pos R
  have fz : FitsRef D κ p e zero := by
    change e "F"+0+1 ≤ 3*span p ∧ 0 < 1
    rw [h.f]; omega
  have fl : FitsRef D κ p e (ptr "L" (.add "F" 1)) := by
    change e "F"+1+0+1 ≤ 3*span p ∧ 0 < 1
    rw [h.f]; omega
  have fr : FitsRef D κ p e (ptr "R" "F") := by
    change e "F"+0+1 ≤ 3*span p ∧ 0 < 1
    rw [h.f]; omega
  let a := put s "L" (2^R) 0
  let c := put a "L" (2^R+1) 0
  let y := put c "R" (2^R) 0
  let w := put y "B" 0 (↑μ)
  let u := put w "Dg" 0 (↑μ+↑l)
  let z := put u "Dg" 0 (↑μ+↑l+1)
  let q := put z "Dg" 0 (↑μ+↑l+1+1)
  have ra : Runs D κ p e (sub zero (ptr "U") (ptr "U")) s a := by
    simpa [a,Stripes.set,zero,ptr,Index.eval,Size.eval,h.f] using Runs.sub (s := s) h.k fz un un
  have rc : Runs D κ p e (.copy (ptr "L" (.add "F" 1)) zero 1) a c := by
    simpa [c,a,Stripes.set,Stripes.get,zero,ptr,Index.eval,Size.eval,h.f,put] using
      Runs.copy_one (s := a) fl fz
  have ry : Runs D κ p e (.copy (ptr "R" "F") zero 1) c y := by
    simpa [y,c,a,Stripes.set,Stripes.get,zero,ptr,Index.eval,Size.eval,h.f,put] using
      Runs.copy_one (s := c) fr fz
  have rw' := Runs.copy_one (s := y) b mid
  rw [show Stripes.get y κ e (ptr "mid") = ↑μ from hc] at rw'
  have ru := Runs.add (s := w) h.k dg mid per
  rw [show Stripes.get w κ e (ptr "mid") = ↑μ from hc,
    show Stripes.get w κ e (ptr "period") = ↑l from hr] at ru
  have rz := Runs.add (s := u) h.k dg dg un
  rw [show Stripes.get u κ e (ptr "U") = 1 from hu,
    show Stripes.get u κ e (ptr "Dg") = ↑μ+↑l by change u "Dg" 0 = _; simp [u,put]] at rz
  have rq := Runs.add (s := z) h.k dg dg un
  rw [show Stripes.get z κ e (ptr "U") = 1 from hu,
    show Stripes.get z κ e (ptr "Dg") = ↑μ+↑l+1 by change z "Dg" 0 = _; simp [z,put]] at rq
  have init : Counter s q R μ l 0 := by
    refine ⟨?_,⟨?_,?_,by simp⟩,?_,?_⟩
    · intro j hj
      simp [scratch] at hj
      simp [q,z,u,w,y,c,a,put,hj]
    · intro j hj
      change c "L" (2^R+j) = _
      interval_cases j <;> simp [c,a,put]
    · intro j hj
      change y "R" (2^R+j) = _
      simp [Nat.eq_zero_of_le_zero hj,y,put]
    · simp [q,z,u,w,put]
    · simp [q,put]; ring
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := fun j t => Counter s t R μ l j)
    (body := tick) (sz := "lgF") (κ := κ) lg init
    (fun d hd _ prev => tick_run (h.bind "moveBit" d) alloc small (by simp [bindVar]) hd hw hu prev)
  exact ⟨t,.cons ra (.cons rc (.cons ry (.cons rw' (.cons ru (.cons rz (.cons rq (.cons rt .nil))))))),
    ht.frame,ht.flags⟩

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

private theorem choose_run (room : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (move : e "moveBit" = d) (hd : d < R) (hi : i < 2^R)
    (flags : Flags s R μ l R) (hist : History s (2^R) d) (dir : s "H" i = plane D d i) :
    ∃ t, Runs D κ p (bindVar e "c" i) choose s t ∧ Preserves s t ["B","Dg"] ∧
      t "Dg" 0 = mask D (wire μ l d) i := by
  let env := bindVar e "c" i
  have safe : Room D p env (2^R) := room.bind "c" i
  have len : env "F" = 2^R := safe.f
  have bit : env "moveBit" = d := by simp [env,bindVar,move]
  have dg : FitsRef D κ p env (ptr "Dg") := local_fits (by decide)
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  let u := if μ+l+3 ≤ d then s "A" i else s "J" i
  let b := put s "Dg" 0 u
  let v := if μ+2 ≤ d then u else s "H" i
  let c := put b "Dg" 0 v
  let t := put c "Dg" 0 (if s "R" d = 0 then 0 else v)
  obtain ⟨fr,component⟩ := mark_ref (κ := κ) (z := "R") (n := 0) safe alloc bit (by decide) hd (by decide)
  have vr : Stripes.get s κ env (mark "R") = if μ+l+3 ≤ d then 1 else 0 := by
    rw [Stripes.get,component]; exact flags.hi d hd.le
  have rb : Runs D κ p env (.select (ptr "Dg") (mark "R") (cell "A") (cell "J")) s b := by
    have sel := Runs.sel (s := s) dg fr (fits (b := "A") room hi (by decide))
      (fits (b := "J") room hi (by decide))
    rw [vr,read,read] at sel
    by_cases h : μ+l+3 ≤ d <;> simpa [b,u,h,Stripes.set,ptr,Index.eval] using sel
  obtain ⟨fl,il⟩ := mark_ref (κ := κ) (z := "L") (n := 0) safe alloc bit (by decide) hd (by decide)
  have vl : Stripes.get b κ env (mark "L") = if μ+2 ≤ d then 1 else 0 := by
    rw [Stripes.get,il]; exact flags.lo d (by omega)
  have rc : Runs D κ p env (.select (ptr "Dg") (mark "L") (ptr "Dg") (cell "H")) b c := by
    have sel := Runs.sel (s := b) dg fl dg (fits (b := "H") room hi (by decide))
    have val : Stripes.get b κ env (ptr "Dg") = u := by change b "Dg" 0 = u; simp [b,put]
    rw [vl,val,read,show b "H" = s "H" from rfl] at sel
    by_cases h : μ+2 ≤ d <;> simpa [c,v,h,Stripes.set,ptr,Index.eval] using sel
  obtain ⟨fk,idx⟩ := keep_ref (κ := κ) safe bit hd
  have fz : FitsRef D κ p env (ptr "L" "F") := by
    change env "F"+0+1 ≤ 3*span p ∧ 0 < 1
    rw [len]; have := Nat.two_pow_pos R; omega
  have zero : Stripes.get c κ env (ptr "L" "F") = 0 := by
    change s "L" (env "F"+0) = 0
    rw [len,flags.lo 0 (by omega),ite_eq_right (by omega)]
  have rt := Runs.sel (s := c) dg fk dg fz
  rw [zero,show Stripes.get c κ env keep = s "R" d by rw [Stripes.get,idx]; rfl,
    show Stripes.get c κ env (ptr "Dg") = v by change c "Dg" 0 = v; simp [c,put]] at rt
  refine ⟨t,.cons rb (.cons rc (.cons rt .nil)),?_,?_⟩
  · intro y hy
    simp at hy
    simp [t,c,b,put,hy]
  simp only [t,put,Function.update_self,u,v,dir,flags.live d hd]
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
    (move : e "moveBit" = d) (hd : d < R)
    (hi : i < 2^R) (flags : Flags s R μ l R)
    (hist : History s (2^R) d) (dir : s "H" i = plane D d i)
    (hx : ∀ j, i ≤ j → j < 2^R → s "X" j = x j)
    (back : ∀ j < 2^R, s "wrap" (2^d+j) = x j) :
    ∃ t, Runs D κ p (bindVar e "c" i) lane s t ∧ Preserves s t ["B","Dg","X"] ∧
      t "X" = Function.update (s "X") i (BitStage.stage .route d (place μ l d).mask x i) := by
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  obtain ⟨a,ra,fa,va⟩ := choose_run (κ := κ) room alloc move hd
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
    (move : e "moveBit" = d) (hd : d < R)
    (flags : Flags s R μ l R) (hist : History s (2^R) d)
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
  obtain ⟨t,rt,ft,out⟩ := lane_run (κ := κ) room alloc move hd hi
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
    (small : 2^R < D.q) (move : e "moveBit" = d)
    (hd : d < R) (hu : s "U" 0 = 1)
    (flags : Flags s R μ l R) (hist : History s (2^R) d)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e round s t ∧ Preserves s t modified ∧ History t (2^R) (d+1) ∧
      Has (t "X") 0 (2^R) (BitStage.stage .route d (place μ l d).mask x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  have len : Size.eval κ e "F" = 2^R := room.f
  obtain ⟨a,ra,ha⟩ := BitPlanes.run (dst := "H") (bit := "moveBit") (d := d)
    room.k hu len small (room.fits (by decide)) (by decide) (by decide) (fun _ _ => move)
  obtain ⟨b,rb,fb,out,tail⟩ := route_run (κ := κ) (x := x) room alloc move hd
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
  flags : Flags t R μ l R
  hist : History t (2^R) d
  data : Has (t "X") 0 (2^R) (state (2^R) μ l x d)
  tail : ∀ i, 2^R ≤ i → t "X" i = s "X" i

/-- Only the scalar values and their joint bound matter. The suffix of X is unchanged. -/
theorem run_window (h : Room D p e (2^R)) (alloc : 2^R ≤ span p)
    (small : 2^R < D.q) (lg : e "lgF" = R)
    (hw : μ+l+3 ≤ R) (hu : s "U" 0 = 1) (hc : s "mid" 0 = ↑μ) (hr : s "period" 0 = ↑l)
    (input : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (sweep (2^R) (compact μ l (R-μ)) x) ∧
      ∀ i, 2^R ≤ i → t "X" i = s "X" i := by
  obtain ⟨a,ra,fa,flags⟩ := seed_run (κ := κ) h alloc small lg hw hu hc hr
  have init : Progress s a R μ l x 0 := by
    refine ⟨fa.more (by simp [scratch,changes,CloseScan.changes]),flags,⟨by simp,by simp,by simp⟩,?_,?_⟩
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
  obtain ⟨t,rt,ft,ht,out,tail⟩ := round_run (κ := κ) (h.bind "moveBit" d) alloc small
    (by simp [bindVar]) hd unit hb.flags hb.hist hb.data
  refine ⟨t,rt,hb.frame.again (ft.more (by simp [modified,changes,CloseScan.changes])),
    hb.flags.keep ft (by decide) (by decide),ht,?_,?_⟩
  · intro i hi
    rw [out i hi,transition x i hi]
  · intro i hi
    rw [tail i hi,hb.tail i hi]

theorem runs (g : FlatTree.Shape) (_lo : 3 ≤ g.e) (hR : g.e+3 ≤ R)
    (b : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑(FlatFold.mu g)) (hrow : s "period" 0 = ↑g.p.l)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (sweep (2^R) (compact (FlatFold.mu g) g.p.l (R-FlatFold.mu g)) x) := by
  have hw : FlatFold.mu g + g.p.l + 3 ≤ R := by rw [(FlatFold.layout g).2]; exact hR
  obtain ⟨t,rt,ft,out,_⟩ := run_window (κ := κ) b.toRoom alloc b.space b.address
    hw hu hcol hrow hx
  exact ⟨t,rt,ft,out⟩

/-- Full result after folding, with decoding on the live prefix even for an empty batch. -/
theorem runs_packed (g : FlatTree.Shape) (lo : 3 ≤ g.e) (hR : g.e+3 ≤ R)
    (b : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (hcol : s "mid" 0 = ↑(FlatFold.mu g)) (hrow : s "period" 0 = ↑g.p.l)
    (hx : Has (s "X") 0 (2^R) (FlatFold.folded D R g x)) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R) (FlatFold.packed D R g x) ∧
      ∀ L, 8*g.cells ≤ 2^R → g.cells ≤ L →
        Has (t "X") 0 g.cells (FlatTree.Grid.decode D L g x) := by
  obtain ⟨t,rt,ft,out⟩ := runs (κ := κ) g lo hR b alloc hu hcol hrow hx
  refine ⟨t,rt,ft,out,?_⟩
  intro L hf hL i hi
  change Has (t "X") 0 (2^R) (FlatFold.packed D R g x) at out
  rw [out i (by omega),FlatFold.packed_at D hR hf hL x hi]

/-! ## Circuit and work on the shared arena -/
namespace Cost

def program (S : ℕ) : Implementation where
  name := "Word-controlled inverse grid compaction"
  sizes := [("K",width S),("F",Sweep.total S),("lgF",Sweep.addrBits S)]
  buffers := ("U" :: "mid" :: "period" :: changes).map fun b => ⟨b,.mul 3 "F","K"⟩
  algorithms := [⟨"WordClose",["X","U","mid","period"],["X"],node⟩]

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem valid (S : ℕ) : (program S).Valid := by
  run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem program_runs {S κ : ℕ}
    {s : Bank (dims S κ)} {x : Mem (dims S κ)}
    (hw : μ+l+3 ≤ Sweep.R S κ) (hu : s "U" 0 = 1)
    (hc : s "mid" 0 = ↑μ) (hr : s "period" 0 = ↑l)
    (input : Has (s "X") 0 (Sweep.L S κ) x) :
    ∃ t, Runs (dims S κ) κ (Sweep.arena S κ) ((program S).sizeEnv κ) node s t ∧
      Preserves s t changes ∧ Has (t "X") 0 (Sweep.L S κ)
        (sweep (Sweep.L S κ) (compact μ l (Sweep.R S κ-μ)) x) ∧
      ∀ i, Sweep.L S κ ≤ i → t "X" i = s "X" i := by
  have hf : 2^Sweep.R S κ ≤ span (Sweep.arena S κ) := (Sweep.span_arena S κ).symm.le
  exact run_window ⟨rfl,rfl,by omega⟩ hf (Sweep.fits_q S κ) rfl hw hu hc hr input

/-- Storage for the nine scratch banks, excluding all interface buffers. -/
def scratchBits (S κ : ℕ) :=
  let g := program S
  ((g.buffers.filter (fun w => w.name ∉ ["X","U","mid","period"])).map fun w =>
    w.length.eval κ (g.sizeEnv κ) * w.width.eval κ (g.sizeEnv κ)).sum

theorem scratch_exact (S κ : ℕ) :
    scratchBits S κ = 27 * Sweep.L S κ * (dims S κ).K := by
  let n := 3 * Sweep.L S κ * (dims S κ).K
  change n+(n+(n+(n+(n+(n+(n+(n+(n+0)))))))) = _
  unfold n
  ring

/-- Seven moving references in the seed loop. -/
def initial (K R : Size) :=
  let ar := K+(K+K+K)
  let sel := K+K+K+K
  let moving := 1+2*K+2*K+2*K+2*K+2*K+2*K+2*K
  let step := sel+(sel+(sel+(sel+(ar+ar))))
  ar+(K+(K+(K+(ar+(ar+(ar+R*(step+moving)))))))

def expanded (F K R : Size) :=
  initial K R + R * CloseScan.Cost.perBit F K R

theorem work_expanded (S : ℕ) :
    node.work (program S) = expanded (Sweep.total S) (width S) (Sweep.addrBits S) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem reported_order (S : ℕ) : (node.work (program S)).order = some ⟨3,4⟩ := by
  rw [work_expanded]
  unfold Sweep.total Sweep.addrBits Sweep.bound
  generalize addr S = n
  cases n <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem work_order (S : ℕ) : IsTheta (node.work (program S)).evalK ⟨3,4⟩ :=
  Size.order_sound (reported_order S)

/-- Nine unit strides in the inner loop, three marker strides and
two full-bank movement charges in the outer loop. -/
private theorem perBit_eval (F K R : Size) (κ : ℕ) :
    (CloseScan.Cost.perBit F K R).evalK κ =
      10*K.evalK κ + 1 + F.evalK κ * (61*K.evalK κ + 3 + 2*R.evalK κ) := by
  let k := K.evalK κ
  let f := F.evalK κ
  let sel := k+k+k+k
  let lane := (sel+(sel+sel)) + ((k+(k+k+k))+(sel+sel))
  let strides := 1+2*k+2*k+2*k+2*k+2*k+2*k+2*k+2*k+2*k
  let route := f*k + f*(lane+strides)
  let save := f*k+(f*k+f*k)
  let full := 3*f*k
  change (BitPlanes.Cost.expanded K F R).evalK κ + (route+save) +
    (1+full+2*k+2*k+2*k+full) = _
  simp only [BitPlanes.Cost.expanded,route,lane,save,strides,full,sel,k,f,Size.evalK,Size.eval]
  ring

theorem exact_work (S κ : ℕ) :
    let K := (dims S κ).K
    let F := Sweep.L S κ
    let R := Sweep.R S κ
    (node.work (program S)).evalK κ =
      (19*K+R*(38*K+1)) + R*(10*K+1+F*(61*K+3+2*R)) := by
  have init (K R : Size) : (initial K R).evalK κ =
      19*K.evalK κ+R.evalK κ*(38*K.evalK κ+1) := by
    simp only [initial,Size.evalK,Size.eval]
    ring
  have eval (F K R : Size) : (expanded F K R).evalK κ =
      (initial K R).evalK κ + R.evalK κ * (CloseScan.Cost.perBit F K R).evalK κ := rfl
  rw [work_expanded,eval,init,perBit_eval]
  rfl

theorem work_bound (S κ : ℕ) :
    (node.work (program S)).evalK κ ≤ 62 * Sweep.R S κ * Sweep.L S κ * (dims S κ).K := by
  rw [exact_work]
  let K := (dims S κ).K
  let F := Sweep.L S κ
  let R := Sweep.R S κ
  have hr : 8 ≤ R := by unfold R Sweep.R Sweep.splits; omega
  have hk : 4*R+6+1 < K := Sweep.signed_room S κ
  have hf : 256 ≤ F := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have first : 19*K ≤ R*(19*K) := by
    have := Nat.mul_le_mul_right (19*K) (show 1 ≤ R by omega)
    omega
  have rest : 19*K + (38*K+1) + (10*K+1) ≤ F*(K-(3+2*R)) := by
    have := Nat.mul_le_mul_right (K-(3+2*R)) hf
    omega
  let lane := 61*K+3+2*R
  have combine : (K-(3+2*R)) + lane = 62*K := by unfold lane; omega
  calc
    _ ≤ R*(19*K) + R*(38*K+1) + R*(10*K+1+F*lane) :=
      Nat.add_le_add_right (Nat.add_le_add_right first _) _
    _ = R*((19*K + (38*K+1) + (10*K+1)) + F*lane) := by ring
    _ ≤ R*(F*(K-(3+2*R)) + F*lane) := Nat.mul_le_mul_left R (Nat.add_le_add_right rest _)
    _ = 62*R*F*K := by rw [← Nat.mul_add,combine]; ring

theorem work_budget (S κ : ℕ) :
    (node.work (program S)).evalK κ ≤ (ShiftScan.Cost.budget S).evalK κ := by
  apply (work_bound S κ).trans
  change _ ≤ (16+140*Sweep.R S κ)*Sweep.L S κ*(dims S κ).K
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Cost
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordClose
