import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTieSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteResolve

/-!
# The two paths between the white ballots

The tie ballot counts the entire warp before any lane reads a suffix.
Within the budget a decided lane skips the exact comparison and the
other lanes use disjoint local frames. Exceeding the budget takes all
lanes to the overflow branch, including the lanes with quick decisions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Decision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Entry (Params Id machine)
open Sum.DecisionFirst.FP (code)
open Trial (accepted params)
open Candidate (valueOf bucketOf prefixOf)
open Offer (verdict distance)
open Scalar
open Choice (FiniteLane)

variable {p : Params} {t : Id p} {s y z : Thread} {e r : Word64} {sh : ℕ}
  {u : Words64 3} {R : Loc → Prop} {M : Mem} {m l used q b : ℕ}

/-- Inputs retained from the candidate block on all paths. -/
structure Input (sh : ℕ) (s : Thread) (e r : Word64) : Prop where
  bucket : s.regs 38 = some (bucketOf r.val)
  value : s.regs 39 = some (Lachesis.ofInt 64 (valueOf sh e.val r.val))
  prefixBits : s.regs 40 = some (prefixOf 0 r.val)
  magnitude : s.regs 50 = some (distance sh e.val r.val)

theorem Input.later (h : Input sh s e r) (keep : ∀ i < 51, y.regs i = s.regs i) :
    Input sh y e r :=
  ⟨(keep _ (by decide)).trans h.bucket,(keep _ (by decide)).trans h.value,
   (keep _ (by decide)).trans h.prefixBits,(keep _ (by decide)).trans h.magnitude⟩

private theorem arguments (hs : sh ≤ 30) (h : Input sh y e r)
    (tie : verdict sh e.val r.val = none)
    (ta : y.regs 162 = some (u 0).val) (tb : y.regs 163 = some (u 1).val)
    (td : y.regs 164 = some (u 2).val) (env : Env Reg Loc) :
    ∀ i < 11, y.val env ((Exact.site sh).pack.src i) = some (params sh e r u i) := by
  have pre := h.prefixBits.trans (congrArg some (Trial.prefix_eq hs tie))
  have small := Offer.distance_lt hs e.val r.val
  have lo := h.magnitude.trans (congrArg some (Nat.mod_eq_of_lt small).symm)
  intro i hi
  interval_cases i
  · exact h.value
  · exact h.bucket
  · exact pre
  · exact lo
  · change some 0 = some (distance sh e.val r.val/2^64)
    exact congrArg some (Nat.div_eq_of_lt small).symm
  · rfl
  · rfl
  · rfl
  · exact ta
  · exact tb
  · exact td

theorem code_tie (o : Option Bool) : code o = 2 ↔ o = none := by
  rcases o with _ | _ | _ <;> decide

private theorem quick (ne : code (verdict sh e.val r.val) ≠ 2) :
    (if code (verdict sh e.val r.val) = 1 then 1 else 0) = (accepted sh e r u).toNat := by
  unfold accepted
  revert ne
  rcases verdict sh e.val r.val with _ | _ | _
  · intro h; exact (h rfl).elim
  · intro; rfl
  · intro; rfl

/-- At the acceptance ballot the count of used triples is ready for the
next round and the lane still holds its candidate and output pointers. -/
structure Ready (s : Thread) (n : ℕ) (ok : Bool) (z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = 2220
  reject : z.regs 2019 = some (!ok).toNat
  accept : z.regs 2020 = some ok.toNat
  mask : z.regs 2021 = some 4294967295
  used : z.regs 149 = some n
  kept : ∀ i < 148, z.regs i = s.regs i

def scratch (t : Id p) := Depot.whole Resolve.white.f t

noncomputable def writes (t : Id p) (sh : ℕ) (e r : Word64) : Loc → Prop :=
  if verdict sh e.val r.val = none then scratch t else blank

noncomputable def image (t : Id p) (sh : ℕ) (e r : Word64) (u : Words64 3) (M : Mem) : Mem :=
  if verdict sh e.val r.val = none then
    Resolve.after Resolve.white.f t (params sh e r u) M else M

theorem image_other {a : Loc} (no : ¬writes t sh e r a) : image t sh e r u M a = M a := by
  unfold writes at no
  unfold image
  split <;> rename_i h
  · rw [ite_eq_left h] at no
    exact Resolve.after_other no
  · rfl

def coins (u : Words64 3) (j : ℕ) := (u ⟨j % 3,Nat.mod_lt _ (by decide)⟩).val

/-- Instructions 176 to 2219 of every shift except 11: the exact comparison
with the denominator `{1,1,2^(22+sh)}`. -/
theorem exact (plain : p.shift ≠ 11) {x : ℕ → ℕ} (hx : Resolve.Bounds x)
    (safe : s.fault = false) (pc : s.pc = 176)
    (input : ∀ i < 11, s.val ((machine p).env t) ((Exact.site p.shift).pack.src i) =
      some (x i))
    (read : ∀ l, scratch t l → R l) :
    FiniteLane (machine p) t R M (Resolve.after Resolve.white.f t x M) s
      (Resolve.Ballot (Resolve.accept x) s) (scratch t) := by
  have cd : Resolve.Code (Exact.site p.shift) (kernel p.base p.width) := by
    change Resolve.Code _ (program p.shift p.width)
    rw [program_eq p.width plain]
    exact Exact.code p.shift p.width
  apply Resolve.run (j := Exact.site p.shift) (args := p.args) (heap := p.heap) (u := t)
    cd hx rfl safe pc input read
  intro b h
  obtain ⟨y,z,q,d,e⟩ := Flag.Ballot.exit (P := machine p) (t := t) (R := R)
    (M := Resolve.after Resolve.white.f t x M) (N := Resolve.after Resolve.white.f t x M)
    (b := Resolve.accept x) (Exact.flag_code p.shift p.width) Flag.white_wf rfl
    (Exact.ballot_code p.shift p.width) rfl rfl (Entry.listed plain t) h.safe h.line h.flag
  refine Choice.Path.plain q.path ⟨e.safe,e.line,e.reject,e.accept,e.mask,?_⟩
  intro r hr
  refine (e.keep r (.inl (hr.trans (by decide)))).trans
    ((d.keep r ?_).trans (h.kept r (hr.trans (of_decide_eq_true rfl))
      (by simp [Exact.site,Exact.arguments])))
  exact ⟨hr.ne,.inl (hr.trans (by decide)),(hr.trans (by decide)).ne,(hr.trans (by decide)).ne,
    by simp [Flag.white]⟩

theorem run (plain : p.shift ≠ 11)
    (h : Tie.Start Tie.white s m l used (code (verdict p.shift e.val r.val)) q b)
    (input : Input p.shift s e r) (fit : used + Tie.count m ≤ 24)
    (loads : verdict p.shift e.val r.val = none → ∀ j < 3,
      Load ((machine p).env t) R M (.sp .global) 8
        (b + 8*Tie.triple q used m l + 8*j) (coins u j))
    (localRead : ∀ a, scratch t a → R a) :
    FiniteLane (machine p) t R M (image t p.shift e r u M) s
      (Ready s (used + Tie.count m) (accepted p.shift e r u)) (writes t p.shift e r) := by
  have hs := p.shift_le
  obtain ⟨y,path,safe,keep,out⟩ := Tie.white_run (N := M) (w := coins u)
    (Entry.listed plain t) h (fun _ k => loads ((code_tie _).mp k))
  have low : ∀ i < 148, y.regs i = s.regs i := fun i hi => keep i (.inl hi)
  refine FiniteLane.before path ?_
  rcases out with ⟨hi,_⟩ | ⟨_,ne,pc,cnt,fl⟩ | ⟨_,k,pc,cnt,ta,tb,td⟩
  · exact absurd fit (not_le.mpr hi)
  · have no : verdict p.shift e.val r.val ≠ none := mt (code_tie _).mpr ne
    rw [image,ite_eq_right no,writes,ite_eq_right no]
    obtain ⟨z,post,ez⟩ := Flag.Ballot.run (R := R) (M := M) (N := M)
      (b := accepted p.shift e r u) (Exact.ballot_code p.shift p.width)
      (Entry.listed plain t) safe pc (fl.trans (congrArg some (quick ne)))
    refine FiniteLane.plain post.path ⟨ez.safe,ez.line,ez.reject,ez.accept,ez.mask,
      (ez.keep _ (.inl (by decide))).trans cnt,?_⟩
    intro i hi
    exact (ez.keep _ (.inl (hi.trans (by decide)))).trans (low i hi)
  · have tie := (code_tie _).mp k
    have f := input.later (fun i hi => low i (hi.trans (by decide)))
    rw [image,ite_eq_left tie,writes,ite_eq_left tie,accepted,tie,Option.getD_none]
    refine FiniteLane.map (exact (t := t) plain
      (Trial.bounds (u := u) hs tie) safe pc (arguments (u := u) hs f tie ta tb td _)
      localRead) ?_
    intro z ez
    exact ⟨ez.safe,ez.line,ez.reject,ez.accept,ez.mask,(ez.kept _ (by decide)).trans cnt,
      fun i hi => (ez.kept _ (hi.trans (by decide))).trans (low i hi)⟩

theorem overflow (plain : p.shift ≠ 11)
    (h : Tie.Start Tie.white s m l used (code (verdict p.shift e.val r.val)) q b)
    (cap : 24 < used + Tie.count m) :
    ∃ z, Lane (machine p) t R M M s z blank ∧ z.fault = false ∧ z.pc = 2239 ∧
      ∀ i < 148, z.regs i = s.regs i := by
  obtain ⟨z,path,safe,keep,out⟩ := Tie.white_run (R := R) (M := M) (N := M)
    (w := fun _ => 0) (Entry.listed plain t) h (fun le => (not_le.mpr cap le).elim)
  refine ⟨z,path,safe,?_,fun _ hi => keep _ (.inl hi)⟩
  rcases out with ⟨_,pc⟩ | ⟨le,_⟩ | ⟨le,_⟩
  · exact pc
  · exact (not_le.mpr cap le).elim
  · exact (not_le.mpr cap le).elim

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Decision
