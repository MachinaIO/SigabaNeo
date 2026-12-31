import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitLoad
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitBits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Pair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Initialization of both digit buffers from the signed image
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Init

variable {draw work : Buffer} {heap : List Alloc} {v : ℕ → ℤ}

private theorem lane (h : Input draw work heap v) (t : Id) :
    Done (machine draw work heap) t work.outside (writes work) (work.image 4 (values (initial v))) := by
  let P := machine draw work heap
  let M := work.image 4 (values (initial v))
  let i := index t
  have hi : i < 31744 := index_bound (by decide) t
  have hc : (P.env t).code = init_digits_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) init_digits_kernel t
  have zeros {j : ℕ} (hj : j < 8) {r : UInt64} (hr : r = u (address i j)) :
      Pair (P.env t) work (initial v) i j r 0 0 :=
    pair h.target le_rfl h.admit rfl _ t (by omega) hr
      (zeroes v i hj _).symm (zeroes v i hj _).symm
  have p₀ := zeros (by decide : 0 < 8) rfl
  have zero {j : ℕ} (hj : j < 8) := zeros hj (slot_eq hi (by omega))
  have p₈ := pair h.target le_rfl h.admit rfl (initial v) t (by decide : 8 < 11)
    (slot_eq hi (by decide)) (lower v i _) (lower v i _)
  have p₉ := pair h.target le_rfl h.admit rfl (initial v) t (by decide : 9 < 11)
    (slot_eq hi (by decide)) (middle v i _) (middle v i _)
  obtain ⟨a,run,ha⟩ := boot h t M
  have apart : ∀ l, written (regions work i 10) l → ¬work.outside l := by
    rw [written_regions]
    exact free
  obtain ⟨b,low,hb⟩ := block (P := P) (M := P.init) (N := M) ha hc hw 53 []
    (regions work i 10) [(19,u (address i 0)),(5,u work.addr),(13,word64 (v i))]
    rfl apart ⟨p₀.low,p₀.high,
      (zero (by decide : 1 < 8)).low,(zero (by decide : 1 < 8)).high,
      (zero (by decide : 2 < 8)).low,(zero (by decide : 2 < 8)).high,
      (zero (by decide : 3 < 8)).low,(zero (by decide : 3 < 8)).high,
      (zero (by decide : 4 < 8)).low,(zero (by decide : 4 < 8)).high,
      (zero (by decide : 5 < 8)).low,(zero (by decide : 5 < 8)).high,
      (zero (by decide : 6 < 8)).low,(zero (by decide : 6 < 8)).high,
      (zero (by decide : 7 < 8)).low,(zero (by decide : 7 < 8)).high,
      p₈.low,p₈.high,p₉.low,p₉.high,rfl,rfl,rfl,trivial⟩
  rw [written_regions] at low
  obtain ⟨c,split,hc'⟩ := unpack32 (R := work.outside) (M := P.init) (N := M)
    (src := 13) (hi := 54) (lo := 53) (x := word64 (v i)) hb hc rfl rfl
  obtain ⟨d,read,hd⟩ := straight (P := P) (R := work.outside) (M := P.init) (N := M)
    hc' hc hw 3 [] [(19,u (address i 0)),(5,u work.addr),
      (55,u (top (v i)).toNat),(57,flag (top (v i)))]
    rfl ⟨rfl,rfl,congrArg some (mask _),congrArg some (test _),trivial⟩
  obtain ⟨e,cmp,he⟩ := bitTest (R := work.outside) (M := P.init) (N := M)
    (src := 57) (dst := 58) (b := flag (top (v i))) hd hc rfl rfl
      (by unfold flag;split <;> simp)
  have p := pair h.target le_rfl h.admit rfl (initial v) t (by decide : 10 < 11)
    (slot_eq hi (by decide)) (highest v i (by decide)) (highest v i (by decide))
  have last : ∀ l, written (fields work i 10) l → ¬work.outside l := by
    rw [written_fields]
    exact fun _ e => e.elim Buffer.apart Buffer.apart
  obtain ⟨z,high,hz⟩ := block (P := P) (M := P.init) (N := M) he hc hw 11 []
    (fields work i 10) [] rfl last ⟨p.low,p.high,trivial⟩
  rw [written_fields] at high
  have all := run.before (low.append (split.before (read.before (cmp.before high))) free)
  rw [← span_succ] at all
  exact done all hz hc rfl (fun _ => Or.inl)

theorem execute (h : Input draw work heap v) :
    Completed (machine draw work heap) (writes work) (work.image 4 (values (initial v))) :=
  complete (C := init_digits_kernel.body) (fun _ => rfl) (by decide) (fun _ => free)
    unique (lane h)

end Init

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
