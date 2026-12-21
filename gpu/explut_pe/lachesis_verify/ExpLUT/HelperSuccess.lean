import ExpLUT.HelperMemory
import ExpLUT.HelperLength
import ExpLUT.HelperRank
import ExpLUT.HelperVector

/-! Helper lane execution with the actual vector preamble, integer body, sparse memory and a uniform fuel bound. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


variable {p : Lane} {h : Heap} {m n : Bytes} {fuel : Nat}

private theorem launch (p : Lane) (h : Heap) (inside : p.i < (p.count+31)/32*32) :
    (p.env h).initial 0 = some 32 ∧
    (p.env h).initial 1 = some (p.i/32) ∧
    (p.env h).initial 2 = some (p.i%32) := by
  have hc : p.i/32 < (p.count+31)/32 := by omega
  simp [Lane.env,Lane.batch,Batch.env,Batch.launch,kernel,KLaunch.env,threadEnv,sregOf,coord,pos,
    Nat.mod_eq_of_lt hc]


def Lane.scalar (p : Lane) (h : Heap) := { p.env h with code := masked p.L }

private theorem afterLead (shape : p.L = 4 ∨ p.L = 7) (inside : p.i < (p.count+31)/32*32) :
    p.Start (p.after.view (p.env h)) := by
  obtain ⟨a,b,c⟩ := launch p h inside
  rcases shape with t|t <;>
    simp [Lane.Start,Lane.after,loaded,staged,t,Replay.Frame.view,Replay.Frame.set,
      Replay.Frame.adv,Std.HashMap.getElem?_insert,a,b,c]

private theorem replaySuccess {tr} (mem : Runs p h m tr n) (shape : p.L = 4 ∨ p.L = 7)
    (fit : p.Fits) (fresh : Fresh m) (fuelOK : 10550000 ≤ fuel)
    (len : tr.length ≤ 82353)
    (cert : Cert (p.scalar h) (fun _ => False) (p.after.view (p.env h))
      ((p.scalar h).code.drop (entry p.L)) tr) : p.Succeeds h m n fuel := by
  have pc : p.after.pc = entry p.L := by unfold Lane.after; rcases shape with t|t <;> rw [t] <;> rfl
  have path := segmentCert cert (by rw [show (p.after.view (p.env h)).pc = entry p.L from pc]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  obtain ⟨ranked,step,small,mask⟩ := helper_rank shape
  have room : entry p.L ≤ 6 := by rcases shape with t|t <;> rw [t] <;> decide
  obtain ⟨u,run,stop⟩ := progress_checked_tail (e := p.env h) (f := p.after) (accept := p.accept h)
    (fuel := fuel-entry p.L) mask ranked step rfl path (by rw [pc]; omega) mem.publish
  refine ⟨u,?_,stop⟩
  rw [← Nat.sub_add_cancel (by omega : entry p.L ≤ fuel),helper_vector shape fit fresh]
  exact run

end Helper
open Helper

theorem helper_success {p : Lane} {h : Heap} {m : Bytes} {fuel : Nat}
    (shape : p.L = 4 ∨ p.L = 7) (fit : p.Fits)
    (inside : p.i < (p.count+31)/32*32) (safe : p.count+31 < 2^31)
    (input : p.i < p.count → p.Eligible h (snapshot h m))
    (fresh : Fresh m) (fuelOK : 10550000 ≤ fuel) :
    ∃ n, p.Succeeds h m n fuel ∧ Fresh n ∧ snapshot h n = p.result (snapshot h m) := by
  have suffix : (p.scalar h).code.drop (entry p.L) = mainBody p.L := by
    change (masked p.L).drop _ = _
    simp [masked]
  have tgt := helper_targets shape suffix
  have start := afterLead (h := h) shape inside
  by_cases test : p.i < p.count
  · obtain ⟨n,run,fr,out⟩ := helper_memory (input test) fit fresh
    exact ⟨n,replaySuccess run shape fit fresh fuelOK (helper_length shape)
      (helper_active (input test).1 tgt start),fr,out⟩
  · have args := (helper_args (h := h) shape fit fresh).1
    exact ⟨m,replaySuccess args shape fit fresh fuelOK (by simp [Lane.args])
        (helper_inactive (by omega) (by omega) shape tgt start),fresh,by rw [Lane.result,ite_eq_right test]⟩

#print axioms helper_success
end ExpLUT
