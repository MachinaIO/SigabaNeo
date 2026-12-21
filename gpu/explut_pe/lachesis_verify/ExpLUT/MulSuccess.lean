import ExpLUT.MulClear
import ExpLUT.MulInverse
import ExpLUT.MulEnd
import ExpLUT.MulLength

/-! Success on the original decoded peMul suffix, parametrized by the accumulator state at final fall-through. This does not assume any run, trace, output or successful checker invocation. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


end MulTail
open MulTail Replay LachesisReplayLink
open Switch (words)

theorem mul_suffix {p : Lane} {s : S} {e : E} (ok : p.Ready) (tgt : Targets p.L e.code)
    (start : p.Start s) :
    Cert e (fun _ => False) s (e.code.drop (beginPC p.L)) p.trace := by
  apply mul_initialize ok tgt start
  intro t regs
  have len : p.L-1+1 = p.L := by rcases ok.shape with h|h <;> omega
  have out := mul_towers (e := e) (tr := Switch.unroll p.grabAt 0 (words p.L) ++
      Switch.unroll p.storeAt 0 (words p.L)) (n := p.L-1) ok (by omega) tgt regs
    (fun _ st => mul_finish ok st)
  rw [len] at out
  exact out

theorem mul_success {p : Lane} {h : Heap} {m : Bytes} {fuel : Nat} {f : Replay.Frame}
    (input : p.Eligible h (snapshot h m)) (fresh : Fresh m) (large : p.L=7 → Saved p m)
    (entry : f.pc = beginPC p.L) (start : p.Start (f.view (p.env h))) (budget : 151049 ≤ fuel) :
    ∃ n u, Checked.drive (p.accept h) (p.env h) (p.init h) (p.env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = (p.env h).code.length ∧ Fresh n ∧
        snapshot h n = p.result (snapshot h m) := by
  have ok := input.1
  obtain ⟨n,mem,fr,bytes⟩ := mul_memory input fresh large
  obtain ⟨ranked,step,small,masked,tgt⟩ := mul_rank ok.shape ok.size
  let e := p.env h
  have cert := mul_suffix (e := { e with code := MulTail.mask p.L }) ok tgt start
  have path := segmentCert cert (by rw [show (f.view (p.env h)).pc = beginPC p.L from entry]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have len := mul_length (p := p) ok.shape
  obtain ⟨u,run,exit⟩ := progress_checked_tail (e := p.env h) (f := f) (accept := p.accept h)
    (fuel := fuel) masked ranked step rfl path (by rw [entry,len]; split <;> omega) mem.publish
  exact ⟨n,u,run,exit,fr,bytes⟩

#print axioms mul_suffix
#print axioms mul_success
end ExpLUT
