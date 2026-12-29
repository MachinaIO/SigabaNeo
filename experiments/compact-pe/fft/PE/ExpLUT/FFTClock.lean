import PE.ExpLUT.FFTRouter

/-!
# A bounded reversal clock

The circuit language iterates in increasing order. Store a single one
at the public limit M in an otherwise zero prefix. In the inner loop
only position i with i+t+1=M commits the candidate. A second public
marker makes the lower bound inclusive. Each tick reads two cells.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatPack.Wire

variable {D : Dims} {κ R m lo i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {M A : Size} {rev : Bool} {x y : Mem D}

structure Clock (R lo m : ℕ) (s : Bank D) : Prop where
  unit : s "U" 0 = 1
  marker : ShiftScan.Marker s lo (2^R)
  pulse : ∀ i < 2^R, s "R" i = if i = m then 1 else 0

theorem Clock.same {xs : List String} (h : Clock R lo m s) (f : Preserves s t xs)
    (hu : "U" ∉ xs := by decide) (hl : "L" ∉ xs := by decide)
    (hr : "R" ∉ xs := by decide) : Clock R lo m t := by
  refine ⟨(congrFun (f _ hu) 0).trans h.unit,?_,?_⟩
  · unfold ShiftScan.Marker; rw [f _ hl]; exact h.marker
  · rw [f _ hr]; exact h.pulse

theorem init_run (h : Context D p e R) (hu : s "U" 0 = 1)
    (ha : A.eval κ e = lo) (hm : M.eval κ e = m) (hl : lo ≤ m) (hf : m ≤ R) :
    ∃ t, Runs D κ p e (init A M) s t ∧ Preserves s t ["R","L"] ∧ Clock R lo m t := by
  have hw := h.alloc
  have hr := Nat.lt_two_pow_self (n := R)
  obtain ⟨a,ra,fa,_,mark,zero⟩ := ShiftScan.setup_run (κ := κ) h.toRoom hu
    (by omega) ha (by omega) (Nat.two_pow_pos _)
  have hz : FitsRef D κ p e (ptr "R" M) := by
    change M.eval κ e + 0 + 1 ≤ 3 * span p ∧ _
    exact ⟨by omega,by decide⟩
  let b := put a "R" m 1
  have uc : a "U" 0 = 1 := by rw [fa _ (by decide),hu]
  have rb : Runs D κ p e (.copy (ptr "R" M) (ptr "U") 1) a b := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,hm,uc,b] using
      Runs.copy_one (s := a) (x := ptr "U") hz (local_fits (by decide))
  have fb : Preserves a b ["R"] := fun _ hx => Function.update_of_ne (by simpa using hx) _ _
  refine ⟨b,.cons ra (.cons rb .nil),(fa.chain fb).more (by simp),uc,mark,?_⟩
  intro i hi
  by_cases he : i = m
  · simp [b,put,he]
  · have z := zero i hi
    simp [BitPlanes.mask] at z
    simp [b,put,he,z]

def fire (rev : Bool) (lo m i j : ℕ) : Prop := lo ≤ i ∧ (rev = true ∨ j+i+1 = m)

instance (rev : Bool) (lo m i j : ℕ) : Decidable (fire rev lo m i j) := by
  unfold fire; infer_instance

theorem high_bound (h : 3 ≤ R) : 2*R < 2^R := by
  induction R, h using Nat.le_induction with
  | base => decide
  | succ R h ih => rw [pow_succ]; omega

theorem active_one (D : Dims) : (1 : ZMod D.q) ≠ 0 := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  exact one_ne_zero

theorem signal_run (rev : Bool) (h : Context D p e R) (hr : 3 ≤ R)
    (cl : Clock R lo m s) (hi : i < m) (hm : m ≤ R) (ix : e "wireIndex" = i)
    (ht : rev = false → e "tick" = j ∧ j < m) :
    ∃ t, Runs D κ p e (signal rev) s t ∧ Preserves s t ["tmp"] ∧
      t "tmp" 0 = if fire rev lo m i j then 1 else 0 := by
  have hw := h.alloc
  have hf := h.f
  have hb := high_bound hr
  have mh : FitsRef D κ p e markRef := by
    change e "F"+e "wireIndex"+0+1 ≤ 3 * span p ∧ _
    exact ⟨by omega,by decide⟩
  have hh : FitsRef D κ p e (high rev) := by
    cases rev
    · obtain ⟨ex,lt⟩ := ht rfl
      change e "tick"+e "wireIndex"+1+0+1 ≤ 3 * span p ∧ _
      exact ⟨by omega,by decide⟩
    · exact local_fits (by decide)
  have hm' : Stripes.get s κ e markRef = if lo ≤ i then 1 else 0 := by
    simp only [Stripes.get,markRef,ptr,Index.eval,Size.eval,hf,ix,List.map_nil,List.sum_nil,
      Nat.add_zero]
    exact cl.marker _ (by omega)
  have hh' : Stripes.get s κ e (high rev) =
      if rev = true ∨ j+i+1=m then 1 else 0 := by
    cases rev
    · obtain ⟨ex,lt⟩ := ht rfl
      simpa [high,Stripes.get,ptr,Index.eval,Size.eval,ex,ix] using cl.pulse (j+i+1) (by omega)
    · exact cl.unit.trans (ite_eq_left (Or.inl rfl)).symm
  refine ⟨_,Runs.sel (s := s) (z := ptr "tmp") (local_fits (by decide)) hh mh hh,?_,?_⟩
  · intro u hu; exact Function.update_of_ne (by simpa [ptr] using hu) _ _
  · simp only [Stripes.set,put,hh',hm',fire]
    by_cases a : rev = true ∨ j+i+1 = m <;>
      simp [a,active_one D,ptr,Index.eval]

theorem mux_run (h : Context D p e R) (s : Bank D) :
    ∃ t, Runs D κ p e mux s t ∧ Preserves s t ["X"] ∧
      ∀ j < 2^R, t "X" j = if s "tmp" 0 = 0 then s "Y" j else s "X" j := by
  let w : Mem D := fun j => if s "tmp" 0 = 0 then s "Y" j else s "X" j
  have init : writes s "X" 0 w = s := by simp [writes]
  have run : Runs D κ p e mux (writes s "X" 0 w) (writes s "X" (2^R) w) := by
    refine Runs.loop (v := fun i => writes s "X" i w) (sz := "F") h.f ?_
    intro i hi
    let u := writes s "X" i w
    let a := bindVar e "c" i
    have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p a (cell b) := by
      simpa [FitsRef,a,cell,Index.eval,Size.eval,bindVar] using hi.trans_le (h.toRoom.fits hb)
    have ft : FitsRef D κ p a (ptr "tmp") := local_fits (by decide)
    have fx := fit "X" (by decide)
    have rs := Runs.sel (s := u) fx ft fx (fit "Y" (by decide))
    rw [← writes_succ]
    simpa [a,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,bindVar,u,writes_current,
      writes_other _ (show "tmp" ≠ "X" by decide),w] using rs
  rw [init] at run
  exact ⟨_,run,writes_frame _ _,fun j hj => writes_before w hj⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
