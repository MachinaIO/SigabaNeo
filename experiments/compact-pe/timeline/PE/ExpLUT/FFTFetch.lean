import PE.ExpLUT.FFTSchedule
import PE.ExpLUT.WordLayout

/-! # Loading the clock in both directions -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

structure Stable (s t : Bank D) : Prop where
  unit : t "U" = s "U"
  degree : t "spread" = s "spread"
  index : t "pos" = s "pos"
  degrees : t "tail" = s "tail"
  indices : t "other" = s "other"
  keep : ∀ b, t (channel b) = s (channel b)

theorem Stable.of_frame {xs : List String} (h : Preserves s t xs)
    (ok : "U" ∉ xs ∧ "spread" ∉ xs ∧ "pos" ∉ xs ∧ "tail" ∉ xs ∧ "other" ∉ xs ∧
      "input" ∉ xs ∧ "part" ∉ xs := by decide) : Stable s t := by
  obtain ⟨u,d,j,a,b,l,r⟩ := ok
  exact ⟨h _ u,h _ d,h _ j,h _ a,h _ b,fun z => by cases z; exact h _ l; exact h _ r⟩

theorem Stable.trans {w : Bank D} (f : Stable s t) (q : Stable t w) : Stable s w :=
  ⟨q.unit.trans f.unit,q.degree.trans f.degree,q.index.trans f.index,
    q.degrees.trans f.degrees,q.indices.trans f.indices,fun b => (q.keep b).trans (f.keep b)⟩

structure Ready (s : Bank D) (r R : ℕ) : Prop extends Prefix s R r (limit r) where
  unit : s "U" 0 = 1

theorem Ready.same (q : Ready s r R) (hu : t "U" = s "U") (hd : t "tail" = s "tail")
    (hj : t "other" = s "other") : Ready t r R :=
  ⟨⟨q.degree.same hd,q.row.same hj⟩,by rw [hu,q.unit]⟩

theorem Ready.next (q : Ready s r R) (h : Stable s t) : Ready t r R :=
  q.same h.unit h.degrees h.indices

theorem Head.next (q : Head s a) (h : Stable s t) : Head t a :=
  ⟨by rw [h.degree,q.d],by rw [h.index,q.j]⟩

theorem pick_run {dst src : String} {field : Slot → ℕ} (inv : Bool)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hi : i < limit r)
    (tick : e "epoch" = i) (hd : dst ∈ localNames) (hs : src ∈ localNames)
    (q : Recorded s src R r field (limit r)) :
    ∃ t, Runs D κ p e (pick inv dst src) s t ∧ Preserves s t [dst] ∧
      t dst 0 = ↑(field (code r inv i)) := by
  have small := hi.trans_le (room h)
  let v : ZMod D.q := ↑(field (code r inv i))
  let t := put s dst 0 v
  refine ⟨t,?_,put_frame _ _ _ _,by simp [t,put,v]⟩
  have fit : FitsRef D κ p e (cell src "epoch" (if inv then "F" else 0)) := by
    cases inv <;> simp [FitsRef,cell,Index.eval,Size.eval,cap_local hs,h.f,tick] <;> omega
  have rr := Runs.copy_one (s := s) (local_fits hd) fit
  cases inv
  · simpa [pick,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,tick,t,v,code,
      (q i hi).1] using rr
  · simpa [pick,Stripes.set,Stripes.get,ptr,cell,Index.eval,Size.eval,tick,t,v,code,
      h.f,(q i hi).2] using rr

theorem fetch_run (inv : Bool) (h : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (hi : i < limit r) (tick : e "epoch" = i)
    (q : Ready s r R) :
    ∃ t, Runs D κ p e (fetch inv) s t ∧ Ready t r R ∧ Head t (code r inv i) ∧
      ∀ b, t (channel b) = s (channel b) := by
  obtain ⟨u,ru,fu,du⟩ := pick_run (κ := κ) (dst := "spread") inv h alloc hi tick
    (by decide) (by decide) q.degree
  obtain ⟨t,rt,ft,jt⟩ := pick_run (κ := κ) (dst := "pos") inv h alloc hi tick
    (by decide) (by decide) (q.row.same (fu _ (by decide)))
  have f := fu.chain ft
  exact ⟨t,.cons ru (.cons rt .nil),q.same (f _ (by decide)) (f _ (by decide)) (f _ (by decide)),
    ⟨by rw [ft _ (by decide),du],jt⟩,fun b => f _ (by cases b <;> decide)⟩

theorem cast_eq {j k : ℕ} (hj : j < D.q) (hk : k < D.q) :
    ((j : ZMod D.q) = k) ↔ j = k := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at this

theorem cast_zero {j : ℕ} (hj : j < D.q) : ((j : ZMod D.q) = 0) ↔ j = 0 := by
  simpa using cast_eq (k := 0) hj (lt_trans Nat.zero_lt_one D.one_lt_q)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
