import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitMemory

/-!
# Only the block leader writes each global partial sum
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Refill (liveAt Saved)
open WorkLayout

/-- Each of the three results occupies two consecutive 64-bit words. The
second and third pairs reuse both the address and the leader predicate. -/
structure SaveSite (C : List PInstr) (pc o : ℕ) (p : UInt64)
    (input : ℕ → ℤ → SymRegs) (after : ℕ → SymRegs) : Prop where
  branch : C[pc]? = some (some (284,true),.bra (pc+3))
  flag : ∀ i v, look (input i v) 284 = some (if i = 0 then 0 else 1)
  skip : ∀ i v, Live (input i v) (after i)
  len : ((C.drop (pc+1)).take 2).length = 2
  write : ∀ e M N start work k v, Stores start e N work k v (off p o) (off p (o+8)) →
    Block.check e blank M N ((C.drop (pc+1)).take 2) (input 0 v) []
      [work.field 8 (2*(start+k)),work.field 8 (2*(start+k)+1)] (fun z => Live z (after 0))

variable {n : ℕ} {P : Machine (CTA n)} {t : CTA n} {s : Thread} {M N : Mem}
    {pc o start k : ℕ} {p : UInt64} {C : List PInstr} {input : ℕ → ℤ → SymRegs}
    {after : ℕ → SymRegs} {z v : ℤ} {work : Buffer}

theorem SaveSite.run (h : SaveSite C pc o p input after)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (out : Stores start (P.env t) N work k v (off p o) (off p (o+8)))
    (hs : Abs s pc (input t.2.val z)) (hz : t.2.val = 0 → z = v) :
    ∃ b, Lane P t blank M N s b (leader (duo work (start+k)) t) ∧
      Abs b (pc+3) (after t.2.val) := by
  have flag := h.flag t.2.val z
  unfold leader
  by_cases he : t.2.val = 0
  · rw [ite_eq_left he,he] at flag ⊢
    rw [he,hz he] at hs
    rw [hz he] at flag
    obtain ⟨a,r,ha⟩ := fall (R := blank) (M := M) (N := N) hs hc h.branch flag
    obtain ⟨b,q,hb⟩ := Block.block (R := blank) (M := M) (N := N) ha hc hw 2 []
      [work.field 8 (2*(start+k)),work.field 8 (2*(start+k)+1)] (after 0) h.len
      (fun _ _ e => e.elim) (h.write _ _ _ _ _ _ _ out)
    rw [twoWrites] at q
    exact ⟨b,r.before q,hb⟩
  · rw [ite_eq_right he] at flag ⊢
    obtain ⟨b,r,hb⟩ := taken (R := blank) (M := M) (N := N) hs hc h.branch flag (by decide)
    exact ⟨b,r,hb.sub (h.skip _ _).sub⟩

def started (a b : Values) (block : ℕ) (p : UInt64) : Saved :=
  (284,fun i => if i = 0 then 0 else 1)::(283,fun _ => p)::gatherFrame a b block

variable (f : Form) (base w : ℕ) (a b : Values) (block : ℕ) (p : UInt64)

theorem saveLow : SaveSite (program f base w).body 269 (0) p
    (fun i v => liveAt firstResult v (started a b block p) i) (Refill.list (started a b block p)) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ _ mem => ⟨mem.first,mem.second,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem saveCross : SaveSite (program f base w).body 455 (64*w) p
    (fun i v => liveAt crossResult v (later b p) i) (Refill.list (later b p)) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ _ mem => ⟨mem.first,mem.second,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem saveHigh : SaveSite (program f base w).body 637 (128*w) p
    (fun i v => liveAt highResult v (later b p) i) (Refill.list (later b p)) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ _ mem => ⟨mem.first,mem.second,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
