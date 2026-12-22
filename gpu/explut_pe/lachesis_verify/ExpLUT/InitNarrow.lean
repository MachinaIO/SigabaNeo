import ExpLUT.InitReads

/-! KeyGen reloads the public message as pairs of u32s and reads the
step count as the low u32 of the first word of the key. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify
variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}


theorem half {a v : Nat} (small : v < 2^32)
    (mem : ∀ j < 4, snapshot l.h m (a+j) = some (byteOf v j))
    (ok : ∀ y, a ≤ y → y < a+4 → Dense.readsByte l.out l.a.n l.i y) :
    CoveredBytes l.h a 4 ∧ Param (l.w m) 4 v (span l.h a 4) := by
  obtain ⟨cov,bytes⟩ := replay_read_span (l.a.batch l.p l.body 0) (k := 4) small mem
  refine ⟨cov,small,bytes,?_⟩
  let check := fun k j => Dense.readsByte l.out l.a.n l.i (absAddr l.h k j)
  have all : (span l.h a 4).all (Dense.checkByte l.h 32 l.i check) = true :=
    replay_span_check cov (fun _ _ => ok _)
  change (span l.h a 4).all (Dense.checkLoad l.h 32 l.i check) = true
  exact List.all_eq_true.mpr fun b hb =>
    by simp [Dense.checkLoad,List.all_eq_true.mp all b hb]

theorem halves {a v : Nat} (small : v < B) (mem : l.addr m a v) (ok : l.readable a) :
    (CoveredBytes l.h a 4 ∧ Param (l.w m) 4 (v%2^32) (span l.h a 4)) ∧
    (CoveredBytes l.h (a+4) 4 ∧ Param (l.w m) 4 (v/2^32) (span l.h (a+4) 4)) := by
  have eq : pack32 v (v / 2^32) = v := by unfold pack32; unfold B at small; omega
  have bound : v / 2^32 < 2^32 := by unfold B at small; omega
  constructor
  · refine half (Nat.mod_lt _ (by decide)) ?_ (fun y lo up => ok _ lo (by omega))
    intro j hj
    have h := pack32_low v (v/2^32) hj
    rw [eq] at h
    exact (mem j (by omega)).trans (congrArg some h)
  · refine half bound ?_ (fun y lo up => ok _ (by omega) (by omega))
    intro j hj
    have h := pack32_hi v (v/2^32) hj
    rw [eq,Nat.mod_eq_of_lt (show v/2^32 < 4294967296 from bound)] at h
    rw [Nat.add_assoc]
    exact (mem (4+j) (by omega)).trans (congrArg some h)

theorem twoHalves {a : Nat} (al : a%8 = 0)
    (lo : CoveredBytes l.h a 4) (hi : CoveredBytes l.h (a+4) 4) (m : Bytes) :
    (l.w m).e.elems (.sp .global) 4 2 a = some [span l.h a 4,span l.h (a+4) 4] := by
  have loc : ∀ i j, (l.w m).e.locate (.sp .global) i j =
      if j%i = 0 then location l.h j else none := by
    intro i j
    change ((l.a.batch l.p l.body 0).launch l.h).allocLoc i j = _
    simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]
  have all : ∀ v, CoveredBytes l.h v 4 →
      (List.range 4).mapM (fun j => (l.w m).e.locate (.sp .global) 1 (v+j)) =
      some (span l.h v 4) := by
    intro v cov
    have one : ∀ j < 4, (l.w m).e.locate (.sp .global) 1 (v+j) = some (cell l.h (v+j)) := by
      intro j hj
      rw [loc,ite_eq_left (Nat.mod_one _)]
      have := cov j hj
      cases hv : location l.h (v+j) <;> simp [cell,hv] at *
    simp [span,show List.range 4 = [0,1,2,3] from rfl,one 1 (by decide),
      one 2 (by decide),one 3 (by decide),show (l.w m).e.locate (.sp .global) 1 v = some (cell l.h v) by
        simpa using one 0 (by decide)]
  have at0 : (location l.h a).isSome = true := lo 0 (by decide)
  simp only [Env.elems,show 4*2 = 8 by rfl,loc,al,ite_true,at0,guard,
    show List.range 2 = [0,1] by rfl,List.mapM_cons,Nat.zero_mul,Nat.add_zero,List.mapM_nil,
    Nat.one_mul]
  all_goals try simp only [loc] at all
  rw [all a lo,all (a+4) hi]; rfl

def lowTag (c : Context) (b : Bank) (u : Nat) : Tag :=
  if c.a.task = .key ∧ b = .third ∧ u = 0 then .num c.steps else .data

theorem Link.narrow (h : Link l c m₀ s x m f) {high : Option Nat}
    (fetch : l.body[s.pc]? = some (none,.ld .weak (.sp .global) 4 (d::high.toList) (.disp p 64 off)))
    (ok : narrowStep c s p off d high = some z) : Progress l c m₀ x m f z := by
  unfold narrowStep at ok
  split at ok
  next b u place =>
    dsimp only at ok
    by_cases read : c.canRead b u
    · rw [ite_eq_left read] at ok
      cases ok
      obtain ⟨valid,nn,w,hw,eq⟩ := h.place place
      obtain ⟨al,lim⟩ := h.region.span _ _ valid
      obtain ⟨small,_,ctrl⟩ := h.valued b u valid
      obtain ⟨⟨lo,low⟩,hi,high'⟩ := halves small (h.resident.full valid read) (h.region.read b u valid (Bool.and_eq_true_iff.mp read).1)
      have hold : Holds l.p (lowTag c b u) (x.words b u%2^32) := by
        unfold lowTag
        split
        next hh => exact ctrl hh.1 hh.2.1 hh.2.2
        trivial
      rw [← Int.toNat_of_nonneg nn] at fetch
      cases high with
      | none =>
        exact h.cycle (globalScalar hw eq (by omega) (locate l m lo (by decide) (by omega)) low) fetch hold rfl
      | some e =>
        have cyc := globalPair (d := d) (e := e) hw eq (by omega) (twoHalves al lo hi m) low high'
        obtain ⟨g,rg,pg,run⟩ := cyc f h.regs_eq (by rw [h.pc];exact fetch)
        refine ⟨g,m,1,le_rfl,?_,run⟩
        exact ⟨h.region,h.fresh,h.valued,h.resident,h.scratch,pg.trans (by rw [h.pc]),rg,
          set (set h.types hold) (t := .data) trivial,h.stored_eq,h.snapshot_eq,h.owns⟩
    simp [read] at ok
  contradiction

end Verify
end ExpLUT.InitPTX
