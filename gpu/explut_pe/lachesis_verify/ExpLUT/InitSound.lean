import ExpLUT.InitSteps
import ExpLUT.InitLaunch

/-! Soundness of data-independent schedule compilation. The remaining
word program has no runtime checks. Its arithmetic, loads and writes
are defined on pure input arrays, including on untaken data branches. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify
variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}


def circuit (c : Context) (cs : Body) (p : Args) : Nat → State → Data → Data
  | 0,_,v => v
  | n+1,q,v =>
    match cs[q.pc]? with
    | some (none,.exit) => v
    | some line =>
      match decodeStep c cs q line with
      | some z => circuit c cs p n z.next (v.exec p z.act)
      | none => v
    | _ => v

theorem used_le {cs : Body} {count used budget : Nat}
    (ok : inspect c cs count s used = .pass budget) : used+1 ≤ budget := by
  induction count generalizing s used with
  | zero => simp [inspect] at ok
  | succ count ih =>
    rw [inspect] at ok
    split at ok
    · cases ok; omega
    · split at ok
      · have := ih ok; omega
      contradiction
    contradiction

theorem Link.sound (h : Link l c m₀ s x m f) {fuel count used budget : Nat}
    (ok : inspect c l.body.toArray count s used = .pass budget)
    (room : budget ≤ fuel+used) :
    ∃ g u q, Link l c m₀ q (circuit c l.body.toArray l.p count s x) u g ∧
      run (l.w m) fuel f = some ⟨{g with pc := l.body.length},u⟩ := by
  induction count generalizing s x f m fuel used with
  | zero => simp [inspect] at ok
  | succ count ih =>
    rw [inspect] at ok
    rw [circuit]
    split at ok
    next fetch =>
      cases ok
      rw [fetch]
      refine ⟨f,m,s,h,?_⟩
      cases fuel with
      | zero => omega
      | succ n =>
        exact leave (w := l.w m) (by rw [h.pc];rw [List.getElem?_toArray] at fetch;exact fetch) rfl
    next line ne fetch =>
      split at ok
      next z stepEq =>
        obtain ⟨g,u,k,bound,link,runEq⟩ := h.step_ok (by simpa using fetch) stepEq
        obtain ⟨v,t,q,r,e⟩ := ih link ok (fuel := fuel-k) (by omega)
        refine ⟨v,t,q,?_,?_⟩
        · rw [fetch]
          split
          · grind
          · rename_i got
            cases got
            rw [stepEq]; exact r
          · rename_i none
            exact False.elim (none _ rfl)
        · have e' := runEq (fuel-k)
          have fuelOk : k ≤ fuel := by
            have := used_le ok
            omega
          rw [Nat.sub_add_cancel fuelOk] at e'
          exact e'.trans e
      contradiction
    contradiction

def seed (a : Mode) (p : Args) (i : Nat) (ws : Words) : Data :=
  ⟨a.after p i (((a.batch p [] 0).env [] i).initial),fun _ => 0,ws,[]⟩

def compute (c : Context) (cs : Body) (p : Args) (ws : Words) (count : Nat) :=
  circuit c cs p count (start c) (seed c.a p c.i ws)

structure Effect (l : Lane) (c : Context) (m u : Bytes) (y : Data) : Prop where
  fresh : Fresh u
  stored_eq : stored l.h u = render l.p (stored l.h m) y.log
  snapshot_eq : snapshot l.h u = render l.p (snapshot l.h m) y.log
  resident : Resident l c u y.words
  writes : ∀ b j v, (b,j,v) ∈ y.log → c.valid b j ∧ c.owned b j ∧ v < B

theorem seed_link {ws : Words} (region : Region l c) (fresh : Fresh m)
    (value : Valued c l.p ws) (resident : Resident l c m ws)
    (entry : l.a.Entry l.p l.i (l.w m) f) :
    Link l c m (start c) (seed c.a l.p c.i ws) m f := by
  refine ⟨region,fresh,value,resident,?_,?_,?_,seed_ok _ region.fits region.flags,rfl,rfl,?_⟩
  · intro v _ hv
    simp [start,Array.getElem?_replicate] at hv
  · simp only [start,region.mode,entry.1]
  · rw [region.mode,region.idx,entry.2]
    rfl
  · simp [seed]

theorem active_sound {ws : Words} {count fuel budget : Nat}
    (front : l.a.Matches l.body l.a.stop) (hi : l.i < l.a.n)
    (region : Region l c) (fresh : Fresh m) (value : Valued c l.p ws)
    (resident : Resident l c m ws) (ok : checkLane c l.body.toArray count = .pass budget)
    (room : budget+(l.a.prologue.length+1) ≤ fuel) (budgetMin : 26 ≤ fuel) :
    ∃ g u, run (l.w m) fuel {pc := (l.w m).e.entry} = some ⟨g,u⟩ ∧ g.pc = l.body.length ∧
      Effect l c m u (compute c l.body.toArray l.p ws count) := by
  obtain ⟨f,entry,_,runEq⟩ := active (h := l.h) (out := l.out) front region.fits fresh hi budgetMin
  have startLink := seed_link region fresh value resident entry
  obtain ⟨g,u,_,link,exec⟩ := startLink.sound
    (fuel := fuel-(l.a.prologue.length+1)) (count := count) (used := 0)
    (budget := budget) ok (by omega)
  exact ⟨_,u,runEq.trans exec,rfl,link.fresh,link.stored_eq,link.snapshot_eq,
    link.resident,link.owns⟩

end Verify
end ExpLUT.InitPTX
